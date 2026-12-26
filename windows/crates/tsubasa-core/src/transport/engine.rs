// SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0

use crate::crypto::{CAP_310, CAP_312, CAP_BACK, CAP_STREAM, PSK_SIZE};
use crate::faketcp::{AutoAct, AutoIn, AutoPhase, AutoWire, AUTO_EVERY};
use crate::link::{
    jittered_duration, HARQConfig, LinkEvent, ReorderBuffer, SizeWindowCalibrator, TsubasaLink,
    REPORT_EVERY,
};
use crate::mimic::{MimicDataShaper, WireShaper, DEFAULT_SHAPE, EARLY_OVERHEAD};
use crate::node::parse_also_endpoints;
use crate::obfs::{ObfsMode, Obfuscator};
use crate::routing::SplitRules;
use crate::stream::{
    LocalTCPBridge, PathEstimator, StreamConfig, StreamConn, StreamError, StreamStats,
    TsubasaStream,
};
use crate::transport::faketcp::{
    FakeTcpDialError, FakeTcpDialParams, FakeTcpDialer, FakeTcpWireBackend,
    FAKE_TCP_LOOK_KEEPALIVE, FAKE_TCP_WIRE_OVERHEAD, IPV6_EXTRA_OVERHEAD,
};
use crate::transport::tcp_tls::TCPTLSStream;
use crate::transport::udp_multipath::{
    UDPMultiPath, CAP_BACK_FLOW_OVER, CAP_BACK_FLOW_SAYS, LOOK_DEFAULT_HOP_S,
};
use crate::transport::{
    decode_hex, parse_duration_seconds, parse_port_range, LogsSnapshot, RingLogger, ServerEndpoint,
    TelemetrySnapshot, TsubasaEngineError, TunnelConfig, TunnelStatsSnapshot,
};
use crate::wire::{DropWindow, ProbeSpec, SizingPolicy};
use parking_lot::Mutex;
use rand::Rng;
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Weak};
use std::time::{Duration, Instant};

/// `rc.3` clean-path FEC rest/widen state (`relay/calm.go`).
#[derive(Default)]
struct CalmFecState {
    got: u64,
    of: u64,
    rebuilt: u64,
    clean: u64,
    wide: u64,
    bare: u64,
    level: u8, // 0 = normal, 1 = wide, 2 = rest
    judging: bool,
    owed: i64,
    due: Option<Instant>,
}

impl CalmFecState {
    const LEVEL_WIDE: u8 = 1;
    const LEVEL_REST: u8 = 2;
    const CALM_MOST: u64 = 64;

    fn look(
        &mut self,
        got: u64,
        of: u64,
        rebuilt: u64,
        now: Instant,
        wait: Duration,
        target: f64,
    ) -> u8 {
        let base = ((3.0 / target.max(1e-6)) as u64).saturating_add(1);
        self.wide = self.wide.max(base);
        self.bare = self.bare.max(base);
        if of < self.of || got < self.got || rebuilt < self.rebuilt {
            self.got = 0;
            self.of = 0;
            self.rebuilt = 0;
            self.judging = false;
        }
        let cur_missing = of.saturating_sub(got) as i64;
        let prev_missing = self.of.saturating_sub(self.got) as i64;
        let gone = cur_missing - prev_missing;
        let back = (rebuilt.saturating_sub(self.rebuilt)) as i64;
        let sent = of.saturating_sub(self.of);
        self.got = got;
        self.of = of;
        self.rebuilt = rebuilt;

        if gone > 0 && self.level > 0 && !self.judging {
            self.bare = (2 * self.bare).min(Self::CALM_MOST * base);
            self.judging = true;
            self.owed = 0;
            self.due = Some(now + wait);
        }
        if self.judging {
            self.owed += gone - back;
            if self.owed <= 0 {
                self.judging = false;
            } else if self.due.is_some_and(|d| now >= d) {
                self.wide = (2 * self.wide).min(Self::CALM_MOST * base);
                self.bare = self.bare.max(self.wide);
                self.judging = false;
            }
        }
        if gone > 0 {
            self.clean = 0;
            self.level = 0;
            return 0;
        }
        self.clean = self.clean.saturating_add(sent);
        if self.clean >= self.bare {
            self.level = Self::LEVEL_REST;
            if self.bare > base && self.clean >= 8 * self.bare {
                self.bare = (self.bare / 2).max(self.wide);
            }
        } else if self.clean >= self.wide {
            self.level = Self::LEVEL_WIDE;
        }
        if self.level > 0 && self.wide > base && self.clean >= 8 * self.wide {
            self.wide /= 2;
        }
        self.level
    }

    fn stirred(&mut self, got: u64, of: u64, rebuilt: u64, now: Instant, wait: Duration, target: f64) -> bool {
        if self.level == 0 && !self.judging {
            return false;
        }
        let was = self.level;
        self.look(got, of, rebuilt, now, wait, target) == 0 && was > 0
    }
}

/// Race-free one-shot gate binding a specific `FakeTcpWireBackend` instance's `on_disconnect`
/// callback to `TsubasaEngine`: ignores disconnects from retired make-before-break transports
/// and preserves any RST that arrived during the install boundary before `arm()`.
struct FakeTcpDisconnectGateState {
    armed: bool,
    retired: bool,
    pending_reason: Option<String>,
}

struct FakeTcpDisconnectGate {
    state: Mutex<FakeTcpDisconnectGateState>,
}

impl FakeTcpDisconnectGate {
    fn new() -> Arc<Self> {
        Arc::new(Self {
            state: Mutex::new(FakeTcpDisconnectGateState {
                armed: false,
                retired: false,
                pending_reason: None,
            }),
        })
    }

    fn signal(&self, reason: &str) -> bool {
        let mut st = self.state.lock();
        if st.retired {
            return false;
        }
        if !st.armed {
            if st.pending_reason.is_none() {
                st.pending_reason = Some(reason.to_string());
            }
            return false;
        }
        st.retired = true;
        true
    }

    fn arm(&self) -> Option<String> {
        let mut st = self.state.lock();
        if st.retired {
            return None;
        }
        st.armed = true;
        if let Some(pending) = st.pending_reason.take() {
            st.retired = true;
            return Some(pending);
        }
        None
    }

    fn retire(&self) {
        let mut st = self.state.lock();
        st.retired = true;
        st.pending_reason = None;
    }
}

#[derive(Clone)]
enum ActiveTransport {
    None,
    Udp(Arc<UDPMultiPath>),
    FakeTcp(Arc<dyn FakeTcpWireBackend>),
    Stream(Arc<TCPTLSStream>),
}

impl ActiveTransport {
    fn name(&self) -> &'static str {
        match self {
            Self::None => "none",
            Self::Udp(_) => "udp",
            Self::FakeTcp(_) => "faketcp",
            Self::Stream(_) => "tcp/tls",
        }
    }

    fn is_datagram(&self) -> bool {
        matches!(self, Self::Udp(_) | Self::FakeTcp(_))
    }
}

struct CoreState {
    running: bool,
    config: Option<TunnelConfig>,
    endpoint: Option<ServerEndpoint>,
    psk: Option<Vec<u8>>,
    shaper: Option<Arc<dyn WireShaper>>,
    hop_range: Option<(u16, u16)>,
    hop_interval_s: f64,
    keepalive_s: f64,

    auto_wire: Option<AutoWire>,
    auto_wire_probe_up: bool,
    auto_wire_last_tick: Instant,
    auto_wire_idle_since: Option<Instant>,

    transport: ActiveTransport,
    link: Option<Arc<TsubasaLink>>,
    calibrator: Option<Arc<SizeWindowCalibrator>>,
    stream_conn: Option<Arc<StreamConn>>,
    stream_token: u32,
    stream_server: String,
    tcp_bridge: Option<Arc<LocalTCPBridge>>,
    have_calib: bool,
    calib_win: DropWindow,
    calib_max_wire: usize,
    started_at: Instant,
    last_rx: Instant,
    last_progress_rx: Instant,
    last_tx: Option<Instant>,
    tx_unanswered_since: Option<Instant>,
    last_keepalive_probe_at: Option<Instant>,
    last_hs: Instant,
    all_dead_since: Option<Instant>,
    consecutive_dead_udps: usize,
    consecutive_faketcp_resets: usize,
    faketcp_reset_backoff_ms: u64,
    faketcp_disconnect_gate: Option<Arc<FakeTcpDisconnectGate>>,
    pending_faketcp_disconnect_reason: Option<String>,
    failover_silent_limit_override: Option<Duration>,
    autowire_tick_override: Option<Duration>,
    reconnecting: bool,
    pending_path_change: bool,
    path_generation: u64,
    announced_harq_link_id: u32,

    bytes_up: u64,
    bytes_down: u64,
    stream_bytes_total: u64,
    session_bytes_down: u64,

    ack_tick_count: usize,
    fec_adapt_rounds: usize,
    fec_last_r: usize,
    fec_log_link_id: u32,
    fec_log_sources: u64,
    fec_log_repairs: u64,
    last_fec_link_id: u32,
    last_fec_symbols: u64,
    calm_fec: CalmFecState,
    last_paths_desc: String,
    stream_late: u64,
    stream_answers: u64,
    stream_began: Option<Instant>,
    timer_stop: Option<Arc<tokio::sync::Notify>>,
}

impl Default for CoreState {
    fn default() -> Self {
        let now = Instant::now();
        Self {
            running: false,
            config: None,
            endpoint: None,
            psk: None,
            shaper: None,
            hop_range: None,
            hop_interval_s: 120.0,
            keepalive_s: 25.0,
            auto_wire: None,
            auto_wire_probe_up: false,
            auto_wire_last_tick: now,
            auto_wire_idle_since: None,
            transport: ActiveTransport::None,
            link: None,
            calibrator: None,
            stream_conn: None,
            stream_token: 0,
            stream_server: String::new(),
            tcp_bridge: None,
            have_calib: false,
            calib_win: DropWindow::default(),
            calib_max_wire: 1360,
            started_at: now,
            last_rx: now,
            last_progress_rx: now,
            last_tx: None,
            tx_unanswered_since: None,
            last_keepalive_probe_at: None,
            last_hs: now,
            all_dead_since: None,
            consecutive_dead_udps: 0,
            consecutive_faketcp_resets: 0,
            faketcp_reset_backoff_ms: 0,
            faketcp_disconnect_gate: None,
            pending_faketcp_disconnect_reason: None,
            failover_silent_limit_override: None,
            autowire_tick_override: None,
            reconnecting: false,
            pending_path_change: false,
            path_generation: 0,
            announced_harq_link_id: 0,
            bytes_up: 0,
            bytes_down: 0,
            stream_bytes_total: 0,
            session_bytes_down: 0,
            ack_tick_count: 0,
            fec_adapt_rounds: 0,
            fec_last_r: 0,
            fec_log_link_id: 0,
            fec_log_sources: 0,
            fec_log_repairs: 0,
            last_fec_link_id: 0,
            last_fec_symbols: 0,
            calm_fec: CalmFecState::default(),
            last_paths_desc: String::new(),
            stream_late: 0,
            stream_answers: 0,
            stream_began: None,
            timer_stop: None,
        }
    }
}

type DeliverFn = Arc<dyn Fn(Vec<Vec<u8>>) + Send + Sync>;

/// Pure Rust `tsubasa-stealth` VPN Tunnel Engine (Wire v2, 100% compatible with Go `v312.25`).
pub struct TsubasaEngine {
    self_weak: Weak<Self>,
    rt: tokio::runtime::Handle,
    state: Mutex<CoreState>,
    reorder: Mutex<Option<ReorderBuffer>>,
    deliver: Mutex<Option<DeliverFn>>,
    faketcp_dialer: Mutex<Option<FakeTcpDialer>>,
    logger: Arc<RingLogger>,
    idle_wake: Arc<tokio::sync::Notify>,
    timers_disarmed: Arc<AtomicBool>,
    idle_timer_turns: Arc<AtomicU64>,
}

impl TsubasaEngine {
    pub const ENGINE_VERSION: &'static str = "3.3.1-rust";

    /// Matches upstream `third_party/tsubasa/relay/warn.go` (`FakeTCPWarning`):
    /// warns when Fake-TCP flows to a non-loopback address open with non-TLS/random-looking bytes.
    pub fn fake_tcp_warning(
        transport: &str,
        obfs_enabled: bool,
        obfs_prefix: &str,
        look: &str,
        server_addr: &str,
    ) -> Option<String> {
        let mode = transport.trim().to_ascii_lowercase();
        if mode != "faketcp" && mode != "faketcp-auto" {
            return None;
        }
        let look_lower = look.trim().to_ascii_lowercase();
        let prefix_lower = obfs_prefix.trim().to_ascii_lowercase();
        if !obfs_enabled || prefix_lower == "tls" || !look_lower.is_empty() || Self::is_loopback_address(server_addr) {
            return None;
        }
        Some(format!(
            "warning: fake-TCP flows to {server_addr} would open with bytes that look random, and a censor is known to block a TCP flow whose first data does, letting through those that begin as TLS or HTTP do. Give both ends a look (look = \"tls\" in yamabiko; -look quic on tsubasa-tun and tsubasa-client, which under TCP headers opens as TLS), or at least the TLS prefix (-obfs-prefix tls, obfs.prefix = \"tls\")."
        ))
    }

    fn is_loopback_address(addr: &str) -> bool {
        let mut host = addr.trim();
        let owned;
        if let Some(ep) = ServerEndpoint::parse(host) {
            owned = ep.host;
            host = owned.as_str();
        }
        if let Some(inner) = host.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
            host = inner;
        }
        if host.eq_ignore_ascii_case("localhost") {
            return true;
        }
        if let Ok(ip4) = host.parse::<Ipv4Addr>() {
            return ip4.is_loopback();
        }
        if let Ok(ip6) = host.parse::<Ipv6Addr>() {
            return ip6.is_loopback();
        }
        false
    }

    #[inline]
    fn note_tx_locked(st: &mut CoreState, now: Instant) {
        let was_idle = st
            .last_tx
            .is_none_or(|prev| now.saturating_duration_since(prev) >= Duration::from_secs(5));
        st.last_tx = Some(now);
        if was_idle || st.tx_unanswered_since.is_none() {
            st.tx_unanswered_since = Some(now);
        }
    }

    /// Arms the active-gear timer loop if it has disarmed to 0 Hz idle.
    #[inline]
    fn arm_active_timers(&self) {
        if self.timers_disarmed.load(Ordering::SeqCst) {
            self.timers_disarmed.store(false, Ordering::SeqCst);
            self.idle_wake.notify_one();
        }
    }

    /// Returns whether the background fast/FEC/failover timers are currently disarmed at 0 Hz.
    pub fn is_timers_disarmed(&self) -> bool {
        self.timers_disarmed.load(Ordering::Acquire)
    }

    /// Monotonic counter incremented each time the background timer task wakes to execute a tick.
    pub fn idle_timer_turns(&self) -> u64 {
        self.idle_timer_turns.load(Ordering::Relaxed)
    }

    /// Registers or clears the pluggable Fake-TCP dialer backend (e.g. `WinDivertSocket` in
    /// elevated `yamabiko-daemon` service mode, or mock loopback dialers in tests).
    pub fn set_faketcp_dialer(&self, dialer: Option<FakeTcpDialer>) {
        *self.faketcp_dialer.lock() = dialer;
    }

    /// Reports whether a Fake-TCP dialer backend is currently registered.
    pub fn has_faketcp_dialer(&self) -> bool {
        self.faketcp_dialer.lock().is_some()
    }

    /// Test hook shortening `on_failover_tick()` silence watchdog threshold without sleeping 6-8s.
    pub fn set_failover_silent_limit_for_testing(&self, limit: Option<Duration>) {
        self.state.lock().failover_silent_limit_override = limit;
    }

    /// Test hook shortening `AutoWire` step period (`AUTO_EVERY = 2s`) for fast deterministic tests.
    pub fn set_autowire_tick_for_testing(&self, tick: Option<Duration>) {
        self.state.lock().autowire_tick_override = tick;
    }

    pub fn new(rt: tokio::runtime::Handle) -> Arc<Self> {
        Arc::new_cyclic(|weak| Self {
            self_weak: weak.clone(),
            rt,
            state: Mutex::new(CoreState::default()),
            reorder: Mutex::new(None),
            deliver: Mutex::new(None),
            faketcp_dialer: Mutex::new(None),
            logger: Arc::new(RingLogger::new(RingLogger::DEFAULT_CAPACITY)),
            idle_wake: Arc::new(tokio::sync::Notify::new()),
            timers_disarmed: Arc::new(AtomicBool::new(false)),
            idle_timer_turns: Arc::new(AtomicU64::new(0)),
        })
    }

    pub fn log(&self, msg: impl AsRef<str>) {
        self.logger.log(msg);
    }

    /// Synchronizes live Rule <-> Global policy changes into `LocalTCPBridge` (TCP:53 virtual DNS DNAT)
    /// and cached `TunnelConfig` so reconnects preserve the latest policy.
    pub fn set_routing_policy(&self, rule_mode: bool) {
        let mut st = self.state.lock();
        let tun_addr = if let Some(ref mut cfg) = st.config {
            cfg.routing_policy = if rule_mode {
                "rule".to_string()
            } else {
                "global".to_string()
            };
            cfg.tun_addr.clone()
        } else {
            String::new()
        };
        if let Some(ref br) = st.tcp_bridge {
            let vdns = if rule_mode && !tun_addr.is_empty() {
                u32::from(SplitRules::virtual_dns_ip(&tun_addr))
            } else {
                0
            };
            br.set_virtual_dns_ip(vdns);
        }
    }

    pub async fn start(
        self: &Arc<Self>,
        raw_config: TunnelConfig,
        deliver_packets: DeliverFn,
    ) -> Result<(), TsubasaEngineError> {
        self.stop();

        let cfg = raw_config.normalized();
        let endpoint = ServerEndpoint::parse(&cfg.server)
            .ok_or_else(|| TsubasaEngineError::InvalidConfig(format!("服务器地址无效: {}", cfg.server)))?;
        let psk = decode_hex(&cfg.psk_hex)
            .filter(|b| b.len() == PSK_SIZE)
            .ok_or_else(|| TsubasaEngineError::InvalidConfig("psk_hex 必须为 32 字节十六进制字符串".into()))?;
        let hop_range = parse_port_range(&cfg.port_hop)?;
        let default_hop = if cfg.is_look_quic() {
            LOOK_DEFAULT_HOP_S
        } else {
            120.0
        };
        let hop_interval = parse_duration_seconds(&cfg.port_hop_interval, default_hop);
        let keepalive_s = parse_duration_seconds(&cfg.keepalive, 25.0);
        // Handshake-time shaper: legacy long obfs wrapper for standard handshakes (`Cap312`
        // switches to `.short()` after session capabilities are negotiated in `establish_udp`).
        let shaper: Option<Arc<dyn WireShaper>> = if cfg.is_look_quic() {
            if cfg.effective_look_name().is_empty() {
                return Err(TsubasaEngineError::InvalidConfig(
                    "QUIC 浏览器拟态模式需要填写伪装域名 (SNI / look_name)".into(),
                ));
            }
            Some(Arc::new(MimicDataShaper::new(&psk, true)))
        } else if cfg.obfs_enabled && !cfg.is_look_tls() {
            Some(Arc::new(Obfuscator::new(
                &psk,
                ObfsMode::from_wire_name(&cfg.obfs_prefix),
            )))
        } else {
            None
        };

        let mode = cfg.transport.to_ascii_lowercase();
        let has_faketcp = self.has_faketcp_dialer();
        let look_is_tls = cfg.look.trim().eq_ignore_ascii_case("tls");

        *self.deliver.lock() = Some(deliver_packets);
        {
            let mut st = self.state.lock();
            let now = Instant::now();
            st.config = Some(cfg.clone());
            st.endpoint = Some(endpoint.clone());
            st.psk = Some(psk.clone());
            st.shaper = shaper.clone();
            st.hop_range = hop_range;
            st.hop_interval_s = hop_interval;
            st.keepalive_s = keepalive_s;
            st.auto_wire = if mode == "faketcp-auto" && has_faketcp && !look_is_tls {
                Some(AutoWire::new())
            } else {
                None
            };
            st.auto_wire_probe_up = false;
            st.auto_wire_last_tick = now;
            st.auto_wire_idle_since = None;
            st.running = true;
            st.bytes_up = 0;
            st.bytes_down = 0;
            st.stream_bytes_total = 0;
            st.session_bytes_down = 0;
            st.started_at = now;
            st.last_rx = now;
            st.last_progress_rx = now;
            st.last_tx = None;
            st.tx_unanswered_since = None;
            st.last_keepalive_probe_at = None;
            st.last_hs = now;
            st.all_dead_since = None;
            st.consecutive_dead_udps = 0;
            st.consecutive_faketcp_resets = 0;
            st.faketcp_reset_backoff_ms = 0;
            if let Some(old_gate) = st.faketcp_disconnect_gate.take() {
                old_gate.retire();
            }
            st.pending_faketcp_disconnect_reason = None;
            st.have_calib = false;
            st.calib_win = DropWindow::default();
            st.calib_max_wire = cfg.max_wire;
            st.reconnecting = false;
            st.pending_path_change = false;
            st.announced_harq_link_id = 0;
            st.last_fec_link_id = 0;
            st.last_fec_symbols = 0;
            st.calm_fec = CalmFecState::default();
            st.stream_late = 0;
            st.stream_answers = 0;
            st.stream_began = None;
        }
        self.timers_disarmed.store(false, Ordering::SeqCst);

        let look_desc = if cfg.look.trim().is_empty() {
            "none".to_string()
        } else {
            format!("{}({})", cfg.look.trim(), cfg.effective_look_name())
        };
        self.logger.log(format!(
            "--- connecting {} (transport={} look={} obfs={} pq={} hop={} paths={} mtu={} engine=rust wire=v2) ---",
            cfg.server,
            mode,
            look_desc,
            cfg.obfs_prefix,
            if cfg.enable_pq { "on" } else { "off" },
            cfg.port_hop,
            cfg.paths,
            cfg.tun_mtu
        ));
        let fake_port = if cfg.fake_tcp_port > 0 {
            cfg.fake_tcp_port
        } else {
            endpoint.port
        };
        let fake_addr_display = if endpoint.host.contains(':') {
            format!("[{}]:{fake_port}", endpoint.host)
        } else {
            format!("{}:{fake_port}", endpoint.host)
        };
        if let Some(warn) = Self::fake_tcp_warning(
            &mode,
            cfg.obfs_enabled,
            &cfg.obfs_prefix,
            &cfg.look,
            &fake_addr_display,
        ) {
            self.logger.log(warn);
        }

        let res = match mode.as_str() {
            "tcp" => self.establish_stream(&endpoint, &psk, &cfg).await,
            "udp" => {
                if look_is_tls {
                    self.logger
                        .log("look=tls is TCP-only -> connecting via TCP TLS mimicry");
                    self.establish_stream(&endpoint, &psk, &cfg).await
                } else {
                    self.establish_udp(
                        &endpoint,
                        &psk,
                        &cfg,
                        shaper,
                        hop_range,
                        hop_interval,
                        6.0,
                        None,
                    )
                    .await
                }
            }
            "faketcp" => {
                if has_faketcp {
                    match self
                        .establish_faketcp(&endpoint, &psk, &cfg, 6.0, None)
                        .await
                    {
                        Ok(()) => Ok(()),
                        Err(FakeTcpDialError::DriverUnavailable(reason)) => {
                            self.logger.log(format!(
                                "faketcp: WinDivert 驱动不可用 ({reason})，自动回落至 UDP / TCP-TLS"
                            ));
                            self.establish_udp_or_stream_fallback(
                                &endpoint,
                                &psk,
                                &cfg,
                                shaper,
                                hop_range,
                                hop_interval,
                                look_is_tls,
                                "faketcp fallback",
                            )
                            .await
                        }
                        Err(FakeTcpDialError::Engine(e)) => Err(e),
                    }
                } else {
                    self.logger.log(
                        "faketcp: 当前未启用 WinDivert 驱动句柄（需管理员服务与用户自行安装的 WinDivert.dll/WinDivert64.sys），自动回落至 UDP / TCP-TLS",
                    );
                    self.establish_udp_or_stream_fallback(
                        &endpoint,
                        &psk,
                        &cfg,
                        shaper,
                        hop_range,
                        hop_interval,
                        look_is_tls,
                        "faketcp fallback",
                    )
                    .await
                }
            }
            "faketcp-auto" => {
                if !has_faketcp {
                    self.logger.log(
                        "faketcp-auto: 未检测到可用 WinDivert 驱动/管理员服务，自动回落至 UDP / TCP-TLS",
                    );
                }
                if look_is_tls {
                    if has_faketcp {
                        match self
                            .establish_faketcp(&endpoint, &psk, &cfg, 6.0, None)
                            .await
                        {
                            Ok(()) => Ok(()),
                            Err(FakeTcpDialError::Engine(
                                e @ TsubasaEngineError::UnsupportedVersion { .. },
                            )) => Err(e),
                            Err(e) => {
                                if self.is_stopped() {
                                    Err(match e {
                                        FakeTcpDialError::Engine(err) => err,
                                        FakeTcpDialError::DriverUnavailable(msg) => {
                                            TsubasaEngineError::SocketFailed(msg)
                                        }
                                    })
                                } else {
                                    self.logger.log(format!(
                                        "faketcp-auto (look=tls) -> Fake-TCP failed ({e}), falling back to TCP/TLS"
                                    ));
                                    self.establish_stream(&endpoint, &psk, &cfg).await
                                }
                            }
                        }
                    } else {
                        self.establish_stream(&endpoint, &psk, &cfg).await
                    }
                } else {
                    match self
                        .establish_udp(
                            &endpoint,
                            &psk,
                            &cfg,
                            shaper,
                            hop_range,
                            hop_interval,
                            6.0,
                            None,
                        )
                        .await
                    {
                        Ok(()) => Ok(()),
                        Err(e @ TsubasaEngineError::UnsupportedVersion { .. }) => Err(e),
                        Err(e) => {
                            if self.is_stopped() {
                                Err(e)
                            } else if has_faketcp {
                                self.logger.log(format!(
                                    "faketcp-auto -> UDP failed ({e}), switching to Fake-TCP"
                                ));
                                match self
                                    .establish_faketcp(&endpoint, &psk, &cfg, 6.0, None)
                                    .await
                                {
                                    Ok(()) => {
                                        if let Some(ref mut aw) = self.state.lock().auto_wire {
                                            aw.mark_started_on_faketcp_dead_udp();
                                        }
                                        Ok(())
                                    }
                                    Err(FakeTcpDialError::Engine(
                                        e @ TsubasaEngineError::UnsupportedVersion { .. },
                                    )) => Err(e),
                                    Err(fe) => {
                                        if self.is_stopped() {
                                            Err(match fe {
                                                FakeTcpDialError::Engine(err) => err,
                                                FakeTcpDialError::DriverUnavailable(msg) => {
                                                    TsubasaEngineError::SocketFailed(msg)
                                                }
                                            })
                                        } else {
                                            self.logger.log(format!(
                                                "faketcp-auto -> Fake-TCP failed ({fe}), falling back to TCP/TLS"
                                            ));
                                            self.establish_stream(&endpoint, &psk, &cfg).await
                                        }
                                    }
                                }
                            } else {
                                self.logger.log(format!(
                                    "faketcp-auto -> UDP failed ({e}), falling back to TCP/TLS"
                                ));
                                self.establish_stream(&endpoint, &psk, &cfg).await
                            }
                        }
                    }
                }
            }
            _ => {
                if look_is_tls {
                    self.establish_stream(&endpoint, &psk, &cfg).await
                } else {
                    self.establish_udp_or_stream_fallback(
                        &endpoint,
                        &psk,
                        &cfg,
                        shaper,
                        hop_range,
                        hop_interval,
                        false,
                        "auto",
                    )
                    .await
                }
            }
        };

        match res {
            Ok(()) => {
                self.install_timers();
                Ok(())
            }
            Err(e) => {
                self.stop();
                Err(e)
            }
        }
    }

    pub fn stop(&self) {
        let (old_tr, old_cal, old_timer, old_sc, old_br, old_gate) = {
            let mut st = self.state.lock();
            st.running = false;
            st.reconnecting = false;
            st.auto_wire = None;
            st.auto_wire_probe_up = false;
            st.auto_wire_idle_since = None;
            st.pending_faketcp_disconnect_reason = None;
            let tr = std::mem::replace(&mut st.transport, ActiveTransport::None);
            let cal = st.calibrator.take();
            let tm = st.timer_stop.take();
            let sc = st.stream_conn.take();
            st.stream_token = 0;
            let br = st.tcp_bridge.take();
            let gate = st.faketcp_disconnect_gate.take();
            st.stream_server.clear();
            st.link = None;
            (tr, cal, tm, sc, br, gate)
        };
        if let Some(gate) = old_gate {
            gate.retire();
        }
        if let Some(br) = old_br {
            br.stop();
        }
        if let Some(sc) = old_sc {
            sc.close();
        }
        if let Some(cal) = old_cal {
            cal.stop();
        }
        if let Some(tm) = old_timer {
            tm.notify_waiters();
        }
        self.timers_disarmed.store(false, Ordering::SeqCst);
        self.idle_wake.notify_waiters();
        *self.reorder.lock() = None;
        *self.deliver.lock() = None;
        match old_tr {
            ActiveTransport::Udp(w) => w.close(),
            ActiveTransport::FakeTcp(w) => w.close(),
            ActiveTransport::Stream(s) => s.close(),
            ActiveTransport::None => {}
        }
    }

    #[allow(clippy::too_many_arguments)]
    async fn establish_udp_or_stream_fallback(
        self: &Arc<Self>,
        endpoint: &ServerEndpoint,
        psk: &[u8],
        cfg: &TunnelConfig,
        shaper: Option<Arc<dyn WireShaper>>,
        hop_range: Option<(u16, u16)>,
        hop_interval: f64,
        look_is_tls: bool,
        label: &str,
    ) -> Result<(), TsubasaEngineError> {
        if look_is_tls {
            return self.establish_stream(endpoint, psk, cfg).await;
        }
        match self
            .establish_udp(endpoint, psk, cfg, shaper, hop_range, hop_interval, 6.0, None)
            .await
        {
            Ok(()) => Ok(()),
            Err(e @ TsubasaEngineError::UnsupportedVersion { .. }) => Err(e),
            Err(e) => {
                if self.is_stopped() {
                    Err(e)
                } else {
                    self.logger
                        .log(format!("{label} -> UDP failed ({e}), falling back to TCP/TLS"));
                    self.establish_stream(endpoint, psk, cfg).await
                }
            }
        }
    }

    /// Reports whether the active datagram session (UDP or Fake-TCP) negotiated `CAP_STREAM` (`1 << 3`).
    pub fn streams_available(&self) -> bool {
        let st = self.state.lock();
        st.running
            && st.transport.is_datagram()
            && st
                .link
                .as_ref()
                .is_some_and(|l| l.has_capability(CAP_STREAM))
    }

    /// Reports whether a live `StreamConn` has been lazily created for this tunnel session.
    pub fn has_active_stream_conn(&self) -> bool {
        self.state
            .lock()
            .stream_conn
            .as_ref()
            .is_some_and(|sc| !sc.is_closed())
    }

    /// Opens a reliable `rc.3` Stripe-Stream directly to `addr` (`"host:port"`)
    /// over the single per-session `StreamConn` (`relay/streams.go:449`).
    pub fn open_stream(&self, addr: &str) -> Result<TsubasaStream, StreamError> {
        let Some(conn) = self.ensure_stream_conn() else {
            return Err(StreamError::Unavailable);
        };
        conn.open(addr)
    }

    pub fn stream_stats(&self) -> Option<StreamStats> {
        self.state
            .lock()
            .stream_conn
            .as_ref()
            .filter(|sc| !sc.is_closed())
            .map(|sc| sc.stats())
    }

    /// Returns the single `StreamConn` for the current server, starting one lazily
    /// if none exists or the previous one closed / belonged to another server (`relay/streams.go:478`).
    fn ensure_stream_conn(&self) -> Option<Arc<StreamConn>> {
        let (conn, old_to_close) = {
            let mut st = self.state.lock();
            if !st.running {
                return None;
            }
            if !st.transport.is_datagram() {
                return None;
            }
            let link = Arc::clone(st.link.as_ref()?);
            if !link.has_capability(CAP_STREAM) {
                return None;
            }
            let server = st.config.as_ref()?.server.clone();

            if let Some(ref existing) = st.stream_conn {
                if !existing.is_closed() && st.stream_server == server {
                    return Some(Arc::clone(existing));
                }
            }
            let old = st.stream_conn.take();
            let token: u32 = rand::thread_rng().gen_range(1..=u32::MAX);
            link.want_reports(REPORT_EVERY);
            let hs_rtt_s = link.handshake_rtt().as_secs_f64();
            let min_rtt_s = link.min_rtt_s();
            let init_rtt = if min_rtt_s > 0.0 {
                min_rtt_s
            } else if hs_rtt_s > 0.0 {
                hs_rtt_s.clamp(0.020, 0.300)
            } else {
                0.300
            };
            let init_mss = link.max_stream_payload_for(token);
            let overhead = link.stream_overhead();

            let weak_send = self.self_weak.clone();
            let weak_send_on = self.self_weak.clone();
            let weak_batch = self.self_weak.clone();
            let weak_mp = self.self_weak.clone();
            let weak_path = self.self_weak.clone();
            let weak_paths = self.self_weak.clone();
            let weak_rep = self.self_weak.clone();
            let weak_310 = self.self_weak.clone();
            let weak_312 = self.self_weak.clone();
            let logger_ref = Arc::clone(&self.logger);

            let mut sc_cfg = StreamConfig::new(
                Arc::new(move |pkt: &[u8], filler: bool| {
                    weak_send
                        .upgrade()
                        .is_some_and(|eng| eng.send_stream_packet(token, pkt, filler))
                }),
                Arc::new(move || {
                    weak_mp
                        .upgrade()
                        .map_or(0, |eng| eng.max_stream_packet_for(token))
                }),
            );
            sc_cfg.send_on_path = Some(Arc::new(move |path: u8, pkt: &[u8], filler: bool| {
                weak_send_on
                    .upgrade()
                    .is_some_and(|eng| eng.send_stream_packet_on(path, token, pkt, filler))
            }));
            sc_cfg.path = Arc::new(move || {
                weak_path
                    .upgrade()
                    .and_then(|eng| eng.current_steady())
                    .unwrap_or_else(|| Arc::new(PathEstimator::new()))
            });
            sc_cfg.paths = Some(Arc::new(move || {
                weak_paths
                    .upgrade()
                    .map(|eng| eng.current_stream_paths())
                    .unwrap_or_else(|| (Vec::new(), 1))
            }));
            sc_cfg.reads_310 = Some(Arc::new(move || {
                weak_310
                    .upgrade()
                    .is_some_and(|eng| eng.current_link_has(CAP_310))
            }));
            sc_cfg.reads_312 = Some(Arc::new(move || {
                weak_312
                    .upgrade()
                    .is_some_and(|eng| eng.current_link_has(CAP_312))
            }));
            sc_cfg.overhead = overhead;
            sc_cfg.send_batch = Some(Arc::new(move |pkts: &[Vec<u8>], fillers: &[bool]| {
                weak_batch
                    .upgrade()
                    .is_some_and(|eng| eng.send_stream_batch(token, pkts, fillers))
            }));
            sc_cfg.reporting = Some(Arc::new(move |again: bool| {
                if let Some(eng) = weak_rep.upgrade() {
                    eng.stream_report_now(again);
                }
            }));
            sc_cfg.initial_rtt_s = init_rtt;
            sc_cfg.initial_mss = if init_mss > 0 { init_mss } else { 1200 };
            sc_cfg.tail_repair = true;
            sc_cfg.idle_timeout_s = 110.0;
            sc_cfg.keepalive_s = if st.keepalive_s > 0.0 && link.peer_announced(CAP_BACK) {
                0.0
            } else {
                20.0
            };
            sc_cfg.log = Some(Arc::new(move |msg: String| logger_ref.log(msg)));

            let sc = StreamConn::new(sc_cfg, &self.rt);
            let sc_wake = Arc::downgrade(&sc);
            link.on_report(Arc::new(move || {
                if let Some(sc) = sc_wake.upgrade() {
                    sc.wake();
                }
            }));
            st.stream_conn = Some(Arc::clone(&sc));
            st.stream_token = token;
            st.stream_server = server;
            (sc, old)
        };
        if let Some(old) = old_to_close {
            old.close();
        }
        self.arm_active_timers();
        Some(conn)
    }

    fn max_stream_packet_for(&self, token: u32) -> usize {
        let st = self.state.lock();
        if !st.running || !st.transport.is_datagram() {
            return 0;
        }
        let mut n = st
            .link
            .as_ref()
            .map_or(0, |l| l.max_stream_payload_for(token));
        if let ActiveTransport::Udp(ref w) = st.transport {
            if w.is_behind_hello() {
                if let Some(ref l) = st.link {
                    let extra = l
                        .current_params()
                        .max_wire
                        .saturating_add(EARLY_OVERHEAD)
                        .saturating_sub(DEFAULT_SHAPE.datagram);
                    n = n.saturating_sub(extra);
                }
            }
        }
        n
    }

    fn current_link_has(&self, cap: u64) -> bool {
        let st = self.state.lock();
        st.running && st.link.as_ref().is_some_and(|l| l.has_capability(cap))
    }

    fn current_stream_paths(&self) -> (Vec<(u8, Arc<PathEstimator>)>, usize) {
        let st = self.state.lock();
        let Some(ref link) = st.link else {
            return (Vec::new(), 1);
        };
        if !st.running {
            return (Vec::new(), 1);
        }
        let (ids, most) = link.stream_paths();
        let list = ids
            .into_iter()
            .map(|id| (id, link.path_estimator(id)))
            .collect();
        (list, most)
    }

    fn current_steady(&self) -> Option<Arc<PathEstimator>> {
        let st = self.state.lock();
        if !st.running {
            return None;
        }
        st.link.as_ref().map(|l| l.steady())
    }

    fn stream_report_now(&self, again: bool) {
        let link = self.state.lock().link.clone();
        if let Some(l) = link {
            l.report_now(again);
            self.arm_active_timers();
        }
    }

    fn send_stream_packet_on(&self, path: u8, token: u32, pkt: &[u8], filler: bool) -> bool {
        let now = Instant::now();
        let (link, tr) = {
            let mut st = self.state.lock();
            if !st.running || !st.transport.is_datagram() {
                return false;
            }
            let Some(ref l) = st.link else {
                return false;
            };
            let link = Arc::clone(l);
            Self::note_tx_locked(&mut st, now);
            st.bytes_up = st.bytes_up.wrapping_add(pkt.len() as u64);
            st.stream_bytes_total = st.stream_bytes_total.wrapping_add(pkt.len() as u64);
            (link, st.transport.clone())
        };
        let Ok(sealed) = link.encode_stream_on(path, token, pkt, filler) else {
            return false;
        };
        let ok = Self::send_wire_bool(&sealed, &tr);
        self.arm_active_timers();
        ok
    }

    fn send_stream_packet(&self, token: u32, pkt: &[u8], filler: bool) -> bool {
        let now = Instant::now();
        let (link, tr) = {
            let mut st = self.state.lock();
            if !st.running || !st.transport.is_datagram() {
                return false;
            }
            let Some(ref l) = st.link else {
                return false;
            };
            let link = Arc::clone(l);
            Self::note_tx_locked(&mut st, now);
            st.bytes_up = st.bytes_up.wrapping_add(pkt.len() as u64);
            st.stream_bytes_total = st.stream_bytes_total.wrapping_add(pkt.len() as u64);
            (link, st.transport.clone())
        };
        let Ok(sealed) = link.encode_stream(token, pkt, filler) else {
            return false;
        };
        let ok = Self::send_wire_bool(&sealed, &tr);
        self.arm_active_timers();
        ok
    }

    fn send_stream_batch(&self, token: u32, pkts: &[Vec<u8>], fillers: &[bool]) -> bool {
        if pkts.is_empty() {
            return true;
        }
        let now = Instant::now();
        let total_bytes: u64 = pkts.iter().map(|p| p.len() as u64).sum();
        let (link, tr) = {
            let mut st = self.state.lock();
            if !st.running || !st.transport.is_datagram() {
                return false;
            }
            let Some(ref l) = st.link else {
                return false;
            };
            let link = Arc::clone(l);
            Self::note_tx_locked(&mut st, now);
            st.bytes_up = st.bytes_up.wrapping_add(total_bytes);
            st.stream_bytes_total = st.stream_bytes_total.wrapping_add(total_bytes);
            (link, st.transport.clone())
        };
        let mut all_ok = true;
        match tr {
            ActiveTransport::FakeTcp(w) => {
                let mut sealed_batch = Vec::with_capacity(pkts.len());
                for (i, pkt) in pkts.iter().enumerate() {
                    let filler = fillers.get(i).copied().unwrap_or(false);
                    match link.encode_stream(token, pkt, filler) {
                        Ok(sealed) => sealed_batch.push(sealed),
                        Err(_) => all_ok = false,
                    }
                }
                if !sealed_batch.is_empty() && !w.send_batch(&sealed_batch) {
                    all_ok = false;
                }
            }
            ActiveTransport::Udp(w) => {
                for (i, pkt) in pkts.iter().enumerate() {
                    let filler = fillers.get(i).copied().unwrap_or(false);
                    match link.encode_stream(token, pkt, filler) {
                        Ok(sealed) => {
                            if !w.send(&sealed) {
                                all_ok = false;
                            }
                        }
                        Err(_) => {
                            all_ok = false;
                        }
                    }
                }
            }
            _ => all_ok = false,
        }
        self.arm_active_timers();
        all_ok
    }

    pub fn push_packets(&self, packets: &[Vec<u8>]) {
        if packets.is_empty() {
            return;
        }
        let (bridge, streams_avail) = {
            let st = self.state.lock();
            if !st.running {
                return;
            }
            let avail = st.transport.is_datagram()
                && st
                    .link
                    .as_ref()
                    .is_some_and(|l| l.has_capability(CAP_STREAM));
            (st.tcp_bridge.clone(), avail)
        };

        let owned_forward: Vec<Vec<u8>>;
        let forward: &[Vec<u8>] = if let Some(ref br) = bridge {
            owned_forward = br.intercept_outbound(packets, streams_avail);
            if owned_forward.is_empty() {
                return;
            }
            &owned_forward
        } else {
            packets
        };

        let (link, transport) = {
            let mut st = self.state.lock();
            if !st.running {
                return;
            }
            Self::note_tx_locked(&mut st, Instant::now());
            (st.link.clone(), st.transport.clone())
        };
        let Some(link) = link else { return };

        let mut total_bytes = 0u64;
        if let ActiveTransport::FakeTcp(ref w) = transport {
            let mut batch = Vec::with_capacity(forward.len());
            for pkt in forward {
                if pkt.is_empty() || pkt.len() > 4096 || (pkt[0] >> 4) != 4 {
                    continue;
                }
                total_bytes = total_bytes.wrapping_add(pkt.len() as u64);
                if let Ok(wires) = link.encode(pkt) {
                    batch.extend(wires);
                }
            }
            if !batch.is_empty() {
                w.send_batch(&batch);
            }
        } else {
            for pkt in forward {
                if pkt.is_empty() || pkt.len() > 4096 || (pkt[0] >> 4) != 4 {
                    continue;
                }
                total_bytes = total_bytes.wrapping_add(pkt.len() as u64);
                if let Ok(wires) = link.encode(pkt) {
                    for w in wires {
                        Self::send_wire(&w, &transport);
                    }
                }
            }
        }
        if total_bytes > 0 {
            {
                let mut st = self.state.lock();
                st.bytes_up = st.bytes_up.wrapping_add(total_bytes);
            }
            if transport.is_datagram() {
                self.arm_active_timers();
            }
        }
    }

    pub fn handle_network_path_change(self: &Arc<Self>) {
        let should_start = {
            let mut st = self.state.lock();
            if !st.running {
                return;
            }
            st.path_generation = st.path_generation.wrapping_add(1);
            if st.reconnecting {
                st.pending_path_change = true;
                false
            } else {
                true
            }
        };
        if !should_start {
            self.logger
                .log("network path changed during reconnect -> interrupting stale attempt");
            return;
        }
        self.logger
            .log("network path changed -> make-before-break reconnect");
        self.trigger_reconnect("network path transition".into(), false, 250, false);
    }

    pub fn telemetry_snapshot(&self) -> TelemetrySnapshot {
        let (log_count, log_seq, log_cap) = self.logger.meta();
        let (running, active, transport, uptime_s, link, bytes_up, bytes_down, s_stats) = {
            let st = self.state.lock();
            let up = if st.running {
                st.started_at.elapsed().as_secs()
            } else {
                0
            };
            let tr_name = if matches!(st.transport, ActiveTransport::Udp(_))
                && st
                    .link
                    .as_ref()
                    .is_some_and(|l| l.has_capability(CAP_STREAM))
            {
                "udp+bbr".to_string()
            } else if matches!(st.transport, ActiveTransport::FakeTcp(_))
                && st
                    .link
                    .as_ref()
                    .is_some_and(|l| l.has_capability(CAP_STREAM))
            {
                "faketcp+bbr".to_string()
            } else {
                st.transport.name().to_string()
            };
            (
                st.running,
                st.config.as_ref().map(|c| c.name.clone()).unwrap_or_default(),
                tr_name,
                up,
                st.link.clone(),
                st.bytes_up,
                st.bytes_down,
                st.stream_conn
                    .as_ref()
                    .filter(|sc| !sc.is_closed())
                    .map(|sc| sc.stats()),
            )
        };
        let Some(link) = link.filter(|_| running) else {
            return TelemetrySnapshot {
                running: false,
                active: String::new(),
                transport: String::new(),
                uptime_s: 0,
                version: Self::ENGINE_VERSION.to_string(),
                pq_secured: false,
                mem_headroom_mb: 0.0,
                stats: TunnelStatsSnapshot::default(),
                paths: Vec::new(),
                log_seq,
                log_count,
                log_cap,
            };
        };

        let (delivered, recovered) = link.delivery_stats();
        let (_, _, _, _, answered) = link.repair_stats();
        let link_rtt_ms = link.last_rtt_s() * 1000.0;
        let link_min_rtt_ms = link.min_rtt_s() * 1000.0;
        let link_bw_mbps = link.btl_bw_bps() * 8.0 / 1_000_000.0;
        let stream_bw_mbps = s_stats.map_or(0.0, |s| s.bandwidth_bps * 8.0 / 1_000_000.0);
        let rtt_ms = if link_rtt_ms > 0.0 {
            link_rtt_ms
        } else {
            s_stats.map_or(0.0, |s| s.srtt_ms)
        };
        let min_rtt_ms = if link_min_rtt_ms > 0.0 {
            link_min_rtt_ms
        } else {
            s_stats.map_or(0.0, |s| s.min_rtt_ms)
        };
        let btlbw_mbps = link_bw_mbps.max(stream_bw_mbps);
        let link_loss_pct = link.inbound_loss() * 100.0;
        let stream_loss_pct = s_stats
            .filter(|s| s.loss_rate >= 0.0)
            .map_or(0.0, |s| s.loss_rate * 100.0);
        let loss_pct = if link_loss_pct > 0.0 {
            link_loss_pct
        } else {
            stream_loss_pct
        };
        let tail_rebuilt = s_stats.map_or(0, |s| s.tail_rebuilt);

        TelemetrySnapshot {
            running: true,
            active,
            transport,
            uptime_s,
            version: Self::ENGINE_VERSION.to_string(),
            pq_secured: link.secured(),
            mem_headroom_mb: 0.0,
            stats: TunnelStatsSnapshot {
                rtt_ms,
                min_rtt_ms,
                btlbw_mbps,
                loss_pct,
                max_wire: link.current_params().max_wire,
                delivered,
                recovered: recovered.wrapping_add(tail_rebuilt),
                bytes_up,
                bytes_down,
                harq_nacks: link.nack_count(),
                harq_answered: answered,
            },
            paths: link.paths_snapshot(),
            log_seq,
            log_count,
            log_cap,
        }
    }

    pub fn logs_snapshot(&self) -> LogsSnapshot {
        self.logger.snapshot()
    }

    fn is_stopped(&self) -> bool {
        !self.state.lock().running
    }

    /// Reports whether the active session has completed ML-KEM-768 post-quantum key upgrade.
    pub fn pq_secured(&self) -> bool {
        self.state
            .lock()
            .link
            .as_ref()
            .is_some_and(|l| l.secured())
    }

    fn parse_tun_addrs(tun_addr: &str) -> Vec<(IpAddr, u8)> {
        let mut out = Vec::new();
        for part in tun_addr.split(',') {
            let s = part.trim();
            let Some((ip_s, bits_s)) = s.split_once('/') else {
                continue;
            };
            if let (Ok(ip), Ok(bits)) = (ip_s.trim().parse::<IpAddr>(), bits_s.trim().parse::<u8>())
            {
                out.push((ip, bits));
            }
        }
        out
    }

    #[allow(clippy::too_many_arguments)]
    async fn establish_udp(
        self: &Arc<Self>,
        endpoint: &ServerEndpoint,
        psk: &[u8],
        cfg: &TunnelConfig,
        shaper: Option<Arc<dyn WireShaper>>,
        hop_range: Option<(u16, u16)>,
        hop_interval: f64,
        timeout_s: f64,
        cancel_check: Option<Arc<dyn Fn() -> bool + Send + Sync>>,
    ) -> Result<(), TsubasaEngineError> {
        let me_cancel = Arc::clone(self);
        let eff_cancel = cancel_check.unwrap_or_else(|| Arc::new(move || me_cancel.is_stopped()));
        let me_rx = Arc::clone(self);
        let on_batch: Arc<dyn Fn(Vec<Vec<u8>>) + Send + Sync> = Arc::new(move |batch| {
            me_rx.handle_inbound_batch(batch, false);
        });
        let look_quic = cfg.is_look_quic();
        let look_name = cfg.effective_look_name().to_string();
        // CRITICAL: Only negotiate CAP_312 when look is set OR obfs is disabled OR obfs is none/tls.
        // Legacy obfs=quic/dtls MUST withhold CAP_312 to avoid framing mismatch!
        let allow_cap312 = look_quic
            || !cfg.obfs_enabled
            || ObfsMode::from_wire_name(&cfg.obfs_prefix).supports_cap312();
        let allow_cap_back = look_quic;

        let (session, p0) = UDPMultiPath::dial_path0(
            endpoint,
            psk,
            shaper.clone(),
            hop_range,
            cfg.enable_pq,
            allow_cap312,
            allow_cap_back,
            look_quic,
            &look_name,
            timeout_s,
            Arc::clone(&eff_cancel),
        )
        .await?;
        let hs_rtt = p0.hs_rtt;
        let rtt_ms = hs_rtt.as_millis() as u64;
        let seeded_rtt = hs_rtt.clamp(Duration::from_millis(20), Duration::from_millis(300));
        let is_312 = session.has_capability(CAP_312);
        let is_back = look_quic && session.has_capability(CAP_BACK);

        // Select active post-handshake shaper (switches to `.short()` when CAP_312 is negotiated).
        let active_shaper: Option<Arc<dyn WireShaper>> = if look_quic {
            let base = MimicDataShaper::new(psk, true);
            if is_312 {
                Some(Arc::new(base.short()))
            } else {
                Some(Arc::new(base))
            }
        } else if cfg.obfs_enabled && !cfg.is_look_tls() {
            let mode = ObfsMode::from_wire_name(&cfg.obfs_prefix);
            let base = Obfuscator::new(psk, mode);
            if is_312 && mode.supports_cap312() {
                Some(Arc::new(base.short()))
            } else {
                Some(Arc::new(base))
            }
        } else {
            None
        };

        // Resolve optional `also=` extra server addresses for multi-path UDP.
        let mut also_addrs = parse_also_endpoints(&cfg.also, endpoint.port).unwrap_or_default();
        if also_addrs.is_empty() && !cfg.also.trim().is_empty() {
            for part in cfg.also.split(',') {
                let item = part.trim();
                if item.is_empty() {
                    continue;
                }
                if let Some(ep_extra) = ServerEndpoint::parse_with_default_port(item, endpoint.port)
                {
                    if let Ok(addr) = UDPMultiPath::resolve_endpoint(&ep_extra).await {
                        also_addrs.push(addr);
                    }
                }
            }
        }
        let has_also = !also_addrs.is_empty();

        let (saved_win, saved_max_wire) = {
            let st = self.state.lock();
            if st.have_calib {
                (st.calib_win, st.calib_max_wire)
            } else {
                (DropWindow::default(), cfg.max_wire)
            }
        };

        let link = Arc::new(
            TsubasaLink::new(session, saved_win, saved_max_wire, SizingPolicy::Auto)
                .map_err(|e| TsubasaEngineError::InvalidConfig(e.to_string()))?,
        );
        link.set_handshake_rtt(seeded_rtt);
        if cfg.fec_enabled {
            link.enable_fec(cfg.fec_gen, cfg.fec_min);
            if cfg.fec_harq {
                link.enable_harq(HARQConfig::default());
            }
        }
        if let Some(ref sh) = active_shaper {
            link.enable_obfs(sh.overhead());
        }

        // Synchronous path-0 two-step CapPQ upgrade BEFORE opening paths 1..N or spawning readers.
        if link.pq_pending() {
            UDPMultiPath::upgrade_link_udp(
                &p0.sock,
                &link,
                active_shaper.as_deref(),
                seeded_rtt,
                &eff_cancel,
            )
            .await?;
        }

        let me_gone = Arc::downgrade(self);
        let on_session_gone: Option<Arc<dyn Fn() + Send + Sync>> = if is_back {
            Some(Arc::new(move || {
                if let Some(eng) = me_gone.upgrade() {
                    eng.logger.log("CapBack: server reported session gone (fieldHere=0) -> reconnecting");
                    eng.trigger_reconnect("CapBack session evicted by server".into(), false, 0, false);
                }
            }))
        } else {
            None
        };

        let wire = UDPMultiPath::start_multipath(
            p0,
            link.id(),
            cfg.paths,
            also_addrs,
            active_shaper.clone(),
            hop_range,
            hop_interval,
            look_quic,
            look_name,
            is_312,
            is_back,
            psk.to_vec(),
            eff_cancel,
            &self.rt,
            Arc::clone(&self.logger),
            on_batch,
            on_session_gone,
        )
        .await;

        link.want_reports(REPORT_EVERY);
        if wire.path_count() > 1 {
            link.open_paths(wire.path_count());
            if has_also {
                link.say_carry_flags(cfg.paths.min(0x3F), false, true);
            }
        }
        let addrs = Self::parse_tun_addrs(&cfg.tun_addr);
        if !addrs.is_empty() {
            link.say_addrs(&addrs);
        }

        let rb = if cfg.reorder || wire.path_count() > 1 {
            let mut b = ReorderBuffer::new(0, 256, Duration::from_millis(40));
            b.accept_late(Duration::from_secs(1));
            Some(b)
        } else {
            None
        };

        let calibrator = Arc::new(SizeWindowCalibrator::new(cfg.max_wire));
        let has_streams = link.has_capability(CAP_STREAM);
        let vdns_ip = if cfg.is_rule_mode() {
            u32::from(SplitRules::virtual_dns_ip(&cfg.tun_addr))
        } else {
            0
        };
        let remote_dns_ip = cfg
            .dns
            .first()
            .and_then(|s| s.parse::<Ipv4Addr>().ok())
            .map(u32::from)
            .unwrap_or(0x0101_0101);

        let (old_tr, old_link, old_cal, stream_to_ping, stream_to_close, old_gate) = {
            let mut st = self.state.lock();
            let now = Instant::now();
            let old_t = std::mem::replace(&mut st.transport, ActiveTransport::Udp(Arc::clone(&wire)));
            let prev_c = st.calibrator.replace(Arc::clone(&calibrator));
            let prev_l = st.link.replace(Arc::clone(&link));
            let prev_g = st.faketcp_disconnect_gate.take();
            st.pending_faketcp_disconnect_reason = None;
            st.consecutive_faketcp_resets = 0;
            st.faketcp_reset_backoff_ms = 0;
            st.session_bytes_down = 0;
            st.last_keepalive_probe_at = None;
            st.last_hs = now;
            st.last_rx = now;
            st.last_progress_rx = now;
            st.tx_unanswered_since = None;
            st.all_dead_since = None;
            st.announced_harq_link_id = 0;
            st.last_fec_link_id = link.id();
            st.last_fec_symbols = 0;
            st.calm_fec = CalmFecState::default();

            if has_streams {
                if let Some(ref br) = st.tcp_bridge {
                    br.set_virtual_dns_ip(vdns_ip);
                } else {
                    let weak_open = self.self_weak.clone();
                    let weak_del = self.self_weak.clone();
                    st.tcp_bridge = Some(LocalTCPBridge::new(
                        cfg.tun_mtu,
                        vdns_ip,
                        remote_dns_ip,
                        Arc::new(move |addr: &str| {
                            weak_open
                                .upgrade()
                                .ok_or(StreamError::Closed)?
                                .open_stream(addr)
                        }),
                        Arc::new(move |pkts: Vec<Vec<u8>>| {
                            if let Some(eng) = weak_del.upgrade() {
                                eng.deliver_from_bridge(pkts);
                            }
                        }),
                        None,
                        &self.rt,
                    ));
                }
            }

            let (to_ping, to_close) = if has_streams && st.stream_server == cfg.server {
                if st.stream_conn.as_ref().is_some_and(|sc| !sc.is_closed()) {
                    (st.stream_conn.clone(), None)
                } else {
                    st.stream_conn = None;
                    st.stream_token = 0;
                    (None, None)
                }
            } else {
                let old_sc = st.stream_conn.take();
                st.stream_token = 0;
                st.stream_server.clear();
                (None, old_sc)
            };
            (old_t, prev_l, prev_c, to_ping, to_close, prev_g)
        };
        if let Some(gate) = old_gate {
            gate.retire();
        }
        if let Some(ref old_l) = old_link {
            link.inherit_rate(old_l);
            if !old_l.pq_pending() {
                link.say_in_place_of(old_l);
            }
        }
        if let Some(c) = old_cal {
            c.stop();
        }
        if let Some(sc) = stream_to_close {
            sc.close();
        }
        *self.reorder.lock() = rb;
        self.retire_old_transport(old_tr);

        self.logger.log(format!(
            "UDP connected session={} rtt={}ms paths={} look={} obfs={} cap312={} back={} pq={} maxWire={} streams={}",
            link.id(),
            rtt_ms,
            wire.path_count(),
            if look_quic { "quic" } else { "none" },
            if look_quic { "mimic-9b" } else { &cfg.obfs_prefix },
            if is_312 { "on" } else { "off" },
            if is_back { "on" } else { "off" },
            if link.secured() { "ml-kem-768" } else { "off" },
            saved_max_wire,
            if has_streams { "on" } else { "off" }
        ));
        if !has_streams {
            self.logger.log(
                "peer did not announce Wire v2 CAP_STREAM; falling back to direct IP-over-UDP packet mode",
            );
        }

        // Push SHAPECFG / FEC declarations immediately on RTT #1 (also piggybacks FIELD_EVERY).
        if let Some(pkt) = link.encode_shape_cfg(saved_win, saved_max_wire) {
            wire.send(&pkt);
        }

        if cfg.fec_enabled && cfg.fec_harq {
            if let Some(pkt) = link.encode_fec_keep(cfg.fec_min, false) {
                wire.send(&pkt);
            }
            self.state.lock().announced_harq_link_id = link.id();
        }
        for pkt in link.tell() {
            wire.send(&pkt);
        }

        // Rebind surviving StreamConn token & report wake callback to the new UDP session (`relay/streams.go:641`).
        if let Some(sc) = stream_to_ping {
            let sc_wake = Arc::downgrade(&sc);
            link.on_report(Arc::new(move || {
                if let Some(sc) = sc_wake.upgrade() {
                    sc.wake();
                }
            }));
            sc.ping();
        }
        self.arm_active_timers();

        let me_req = Arc::clone(self);
        let me_res = Arc::clone(self);
        let log_ref = Arc::clone(&self.logger);
        calibrator.spawn(
            &self.rt,
            Arc::new(move |gen, specs: Vec<ProbeSpec>| {
                let (link, tr, running) = {
                    let st = me_req.state.lock();
                    (st.link.clone(), st.transport.clone(), st.running)
                };
                if !running {
                    return false;
                }
                if let (Some(l), ActiveTransport::Udp(w)) = (link, tr) {
                    if let Ok(pkt) = l.encode_probe_req(gen, &specs) {
                        me_req.arm_active_timers();
                        return w.send(&pkt);
                    }
                }
                false
            }),
            Arc::new(move |win, max_w| {
                let (link, tr) = {
                    let mut st = me_res.state.lock();
                    st.have_calib = true;
                    st.calib_win = win;
                    st.calib_max_wire = max_w;
                    (st.link.clone(), st.transport.clone())
                };
                if let Some(l) = link {
                    let _ = l.set_window(win, max_w);
                    if let ActiveTransport::Udp(w) = tr {
                        if let Some(pkt) = l.encode_shape_cfg(win, max_w) {
                            w.send(&pkt);
                            me_res.arm_active_timers();
                        }
                    }
                }
                me_res
                    .logger
                    .log(format!("calibrated: shaping wire [{},{}] maxWire={}", win.lo, win.hi, max_w));
            }),
            Arc::new(move |m| log_ref.log(m)),
        );

        Ok(())
    }

    async fn establish_faketcp(
        self: &Arc<Self>,
        endpoint: &ServerEndpoint,
        psk: &[u8],
        cfg: &TunnelConfig,
        timeout_s: f64,
        cancel_check: Option<Arc<dyn Fn() -> bool + Send + Sync>>,
    ) -> Result<(), FakeTcpDialError> {
        let Some(dialer) = self.faketcp_dialer.lock().clone() else {
            return Err(FakeTcpDialError::DriverUnavailable(
                "未注册 WinDivert Fake-TCP 驱动后端".into(),
            ));
        };
        let target_port = if cfg.fake_tcp_port > 0 {
            cfg.fake_tcp_port
        } else {
            endpoint.port
        };
        let fake_endpoint = ServerEndpoint {
            host: endpoint.host.clone(),
            port: target_port,
        };
        let me_cancel = Arc::clone(self);
        let eff_cancel = cancel_check.unwrap_or_else(|| Arc::new(move || me_cancel.is_stopped()));
        let me_rx = Arc::clone(self);
        let on_batch: Arc<dyn Fn(Vec<Vec<u8>>) + Send + Sync> = Arc::new(move |batch| {
            me_rx.handle_inbound_batch(batch, false);
        });

        let disconnect_gate = FakeTcpDisconnectGate::new();
        let gate_cb = Arc::clone(&disconnect_gate);
        let me_disc = Arc::downgrade(self);
        let on_disconnect: Arc<dyn Fn(String) + Send + Sync> = Arc::new(move |reason| {
            if !gate_cb.signal(&reason) {
                return;
            }
            if let Some(eng) = me_disc.upgrade() {
                eng.on_faketcp_disconnected(reason);
            }
        });

        let cfg_for_link = cfg.clone();
        let make_link = Arc::new(
            move |session: crate::crypto::TsubasaSession,
                  hs_rtt: Duration,
                  obfs_overhead: usize,
                  is_v6: bool|
                  -> Result<Arc<TsubasaLink>, TsubasaEngineError> {
                let extra = FAKE_TCP_WIRE_OVERHEAD + if is_v6 { IPV6_EXTRA_OVERHEAD } else { 0 };
                let max_wire = cfg_for_link.max_wire.saturating_sub(extra).max(576);
                let l = TsubasaLink::new(session, DropWindow::default(), max_wire, SizingPolicy::Auto)
                    .map_err(|e| TsubasaEngineError::InvalidConfig(e.to_string()))?;
                l.set_handshake_rtt(hs_rtt.clamp(Duration::from_millis(20), Duration::from_millis(300)));
                if cfg_for_link.fec_enabled {
                    l.enable_fec(cfg_for_link.fec_gen, cfg_for_link.fec_min);
                    if cfg_for_link.fec_harq {
                        l.enable_harq(HARQConfig::default());
                    }
                }
                if obfs_overhead > 0 {
                    l.enable_obfs(obfs_overhead);
                }
                Ok(Arc::new(l))
            },
        );

        let params = FakeTcpDialParams {
            endpoint: fake_endpoint.clone(),
            psk: psk.to_vec(),
            look: cfg.look.trim().to_string(),
            look_name: cfg.effective_look_name().to_string(),
            obfs_enabled: cfg.obfs_enabled,
            obfs_prefix: cfg.obfs_prefix.clone(),
            enable_pq: cfg.enable_pq,
            timeout: Duration::from_secs_f64(timeout_s.max(1.0)),
            cancel_check: eff_cancel,
            logger: Arc::clone(&self.logger),
            make_link,
            on_datagram_batch: on_batch,
            on_disconnect,
        };

        let (link, wire, hs_rtt) = tokio::task::spawn_blocking(move || dialer(params))
            .await
            .map_err(|e| {
                FakeTcpDialError::Engine(TsubasaEngineError::HandshakeFailed(format!(
                    "faketcp dial task failed: {e}"
                )))
            })??;

        let rtt_ms = hs_rtt.as_millis() as u64;
        link.want_reports(REPORT_EVERY);
        let addrs = Self::parse_tun_addrs(&cfg.tun_addr);
        if !addrs.is_empty() {
            link.say_addrs(&addrs);
        }

        let rb = if cfg.reorder {
            let mut b = ReorderBuffer::new(0, 256, Duration::from_millis(40));
            b.accept_late(Duration::from_secs(1));
            Some(b)
        } else {
            None
        };

        let has_streams = link.has_capability(CAP_STREAM);
        let vdns_ip = if cfg.is_rule_mode() {
            u32::from(SplitRules::virtual_dns_ip(&cfg.tun_addr))
        } else {
            0
        };
        let remote_dns_ip = cfg
            .dns
            .first()
            .and_then(|s| s.parse::<Ipv4Addr>().ok())
            .map(u32::from)
            .unwrap_or(0x0101_0101);

        let (old_tr, old_link, old_cal, stream_to_ping, stream_to_close, old_gate) = {
            let mut st = self.state.lock();
            if !st.running {
                drop(st);
                disconnect_gate.retire();
                wire.close();
                return Err(FakeTcpDialError::Engine(TsubasaEngineError::Cancelled));
            }
            let now = Instant::now();
            let old_t = std::mem::replace(
                &mut st.transport,
                ActiveTransport::FakeTcp(Arc::clone(&wire)),
            );
            let prev_c = st.calibrator.take();
            let prev_l = st.link.replace(Arc::clone(&link));
            let prev_g = st
                .faketcp_disconnect_gate
                .replace(Arc::clone(&disconnect_gate));
            st.pending_faketcp_disconnect_reason = None;
            st.session_bytes_down = 0;
            st.last_keepalive_probe_at = None;
            st.last_hs = now;
            st.last_rx = now;
            st.last_progress_rx = now;
            st.tx_unanswered_since = None;
            st.all_dead_since = None;
            st.announced_harq_link_id = 0;
            st.last_fec_link_id = link.id();
            st.last_fec_symbols = 0;
            st.calm_fec = CalmFecState::default();

            if has_streams {
                if let Some(ref br) = st.tcp_bridge {
                    br.set_virtual_dns_ip(vdns_ip);
                } else {
                    let weak_open = self.self_weak.clone();
                    let weak_del = self.self_weak.clone();
                    st.tcp_bridge = Some(LocalTCPBridge::new(
                        cfg.tun_mtu,
                        vdns_ip,
                        remote_dns_ip,
                        Arc::new(move |addr: &str| {
                            weak_open
                                .upgrade()
                                .ok_or(StreamError::Closed)?
                                .open_stream(addr)
                        }),
                        Arc::new(move |pkts: Vec<Vec<u8>>| {
                            if let Some(eng) = weak_del.upgrade() {
                                eng.deliver_from_bridge(pkts);
                            }
                        }),
                        None,
                        &self.rt,
                    ));
                }
            }

            let (to_ping, to_close) = if has_streams && st.stream_server == cfg.server {
                if st.stream_conn.as_ref().is_some_and(|sc| !sc.is_closed()) {
                    (st.stream_conn.clone(), None)
                } else {
                    st.stream_conn = None;
                    st.stream_token = 0;
                    (None, None)
                }
            } else {
                let old_sc = st.stream_conn.take();
                st.stream_token = 0;
                st.stream_server.clear();
                (None, old_sc)
            };
            (old_t, prev_l, prev_c, to_ping, to_close, prev_g)
        };
        if let Some(gate) = old_gate {
            gate.retire();
        }
        if let Some(ref old_l) = old_link {
            link.inherit_rate(old_l);
            if !old_l.pq_pending() {
                link.say_in_place_of(old_l);
            }
        }
        if let Some(c) = old_cal {
            c.stop();
        }
        if let Some(sc) = stream_to_close {
            sc.close();
        }
        *self.reorder.lock() = rb;
        self.retire_old_transport(old_tr);

        let max_wire = link.current_params().max_wire;
        self.logger.log(format!(
            "Fake-TCP connected endpoint={}:{} session={} rtt={}ms cap312={} pq={} maxWire={} streams={}",
            fake_endpoint.host,
            fake_endpoint.port,
            link.id(),
            rtt_ms,
            if link.has_capability(CAP_312) { "on" } else { "off" },
            if link.secured() { "ml-kem-768" } else { "off" },
            max_wire,
            if has_streams { "on" } else { "off" }
        ));

        if let Some(pkt) = link.encode_shape_cfg(DropWindow::default(), max_wire) {
            wire.send(&pkt);
        }
        if cfg.fec_enabled && cfg.fec_harq {
            if let Some(pkt) = link.encode_fec_keep(cfg.fec_min, false) {
                wire.send(&pkt);
            }
            self.state.lock().announced_harq_link_id = link.id();
        }
        for pkt in link.tell() {
            wire.send(&pkt);
        }
        if let Some(sc) = stream_to_ping {
            let sc_wake = Arc::downgrade(&sc);
            link.on_report(Arc::new(move || {
                if let Some(sc) = sc_wake.upgrade() {
                    sc.wake();
                }
            }));
            sc.ping();
        }
        self.arm_active_timers();

        // Arm the disconnect gate AFTER install; if an RST arrived during the handoff window, dispatch now.
        if let Some(early_reason) = disconnect_gate.arm() {
            let me = Arc::clone(self);
            self.rt.spawn(async move {
                me.on_faketcp_disconnected(early_reason);
            });
        }

        Ok(())
    }

    fn on_faketcp_disconnected(self: &Arc<Self>, reason: String) {
        let decision = {
            let mut st = self.state.lock();
            if !st.running {
                return;
            }
            if st.reconnecting {
                if st.pending_faketcp_disconnect_reason.is_none() {
                    st.pending_faketcp_disconnect_reason = Some(reason);
                }
                return;
            }
            let Some(is_auto_faketcp) = st
                .config
                .as_ref()
                .map(|c| c.transport.eq_ignore_ascii_case("faketcp-auto"))
            else {
                return;
            };
            st.consecutive_faketcp_resets += 1;
            let next_backoff = if st.faketcp_reset_backoff_ms == 0 {
                250
            } else {
                (st.faketcp_reset_backoff_ms * 2).min(2000)
            };
            st.faketcp_reset_backoff_ms = next_backoff;
            st.all_dead_since = None;
            st.tx_unanswered_since = None;
            st.last_keepalive_probe_at = None;

            let escalate_stream = is_auto_faketcp && st.consecutive_faketcp_resets >= 2;
            if escalate_stream {
                if let Some(ref mut aw) = st.auto_wire {
                    if aw.is_faketcp() {
                        aw.switch_failed();
                    }
                }
            }
            (next_backoff, st.consecutive_faketcp_resets, escalate_stream)
        };
        let (wait_ms, resets, escalate_stream) = decision;

        if escalate_stream {
            self.logger.log(format!(
                "Fake-TCP disconnected ({reason}, consecutive={resets} in faketcp-auto) -> falling back to TCP/TLS in {wait_ms}ms"
            ));
            self.trigger_reconnect(reason, true, wait_ms, false);
        } else {
            self.logger.log(format!(
                "Fake-TCP disconnected ({reason}, consecutive={resets}) -> make-before-break Fake-TCP reconnect in {wait_ms}ms"
            ));
            self.trigger_reconnect(reason, false, wait_ms, true);
        }
    }

    async fn establish_stream(
        self: &Arc<Self>,
        endpoint: &ServerEndpoint,
        psk: &[u8],
        cfg: &TunnelConfig,
    ) -> Result<(), TsubasaEngineError> {
        let me_rx = Arc::clone(self);
        let me_disc = Arc::clone(self);
        let (link, stream, hs_rtt) = TCPTLSStream::dial_and_handshake(
            endpoint,
            psk,
            &cfg.tcp_sni,
            cfg.tcp_insecure,
            cfg.enable_pq,
            &cfg.look,
            cfg.effective_look_name(),
            &self.rt,
            Arc::new(move |msg| me_rx.handle_inbound_batch(vec![msg], true)),
            Arc::new(move |reason| {
                me_disc.on_stream_disconnected(reason);
            }),
        )
        .await?;

        link.set_handshake_rtt(hs_rtt.clamp(Duration::from_millis(20), Duration::from_millis(300)));
        link.want_reports(REPORT_EVERY);
        let addrs = Self::parse_tun_addrs(&cfg.tun_addr);
        if !addrs.is_empty() {
            link.say_addrs(&addrs);
        }

        let (old_tr, old_link, old_cal, old_sc, old_br, old_gate) = {
            let mut st = self.state.lock();
            if let (ActiveTransport::Stream(_), Some(ref prev_l)) = (&st.transport, &st.link) {
                let (late, answers) = prev_l.lateness();
                st.stream_late = late;
                st.stream_answers = answers;
            }
            link.seed_lateness(st.stream_late, st.stream_answers);
            let now = Instant::now();
            let old_t =
                std::mem::replace(&mut st.transport, ActiveTransport::Stream(Arc::clone(&stream)));
            let prev_c = st.calibrator.take();
            let prev_sc = st.stream_conn.take();
            st.stream_token = 0;
            let prev_br = st.tcp_bridge.take();
            let prev_g = st.faketcp_disconnect_gate.take();
            st.pending_faketcp_disconnect_reason = None;
            st.consecutive_faketcp_resets = 0;
            st.faketcp_reset_backoff_ms = 0;
            st.session_bytes_down = 0;
            st.last_keepalive_probe_at = None;
            st.stream_server.clear();
            let prev_l = st.link.replace(Arc::clone(&link));
            st.last_hs = now;
            st.last_rx = now;
            st.last_progress_rx = now;
            st.tx_unanswered_since = None;
            st.all_dead_since = None;
            st.consecutive_dead_udps = 0;
            st.stream_began = Some(now);
            (old_t, prev_l, prev_c, prev_sc, prev_br, prev_g)
        };
        if let Some(gate) = old_gate {
            gate.retire();
        }
        if let Some(ref old_l) = old_link {
            if !old_l.pq_pending() {
                link.say_in_place_of(old_l);
            }
        }
        if let Some(br) = old_br {
            br.stop();
        }
        if let Some(sc) = old_sc {
            sc.close();
        }
        if let Some(c) = old_cal {
            c.stop();
        }
        *self.reorder.lock() = None;
        self.retire_old_transport(old_tr);

        let me_disc2 = Arc::clone(self);
        stream.start_pulse(
            &self.rt,
            Arc::clone(&link),
            Arc::new(move |reason| {
                me_disc2.on_stream_disconnected(reason);
            }),
        );
        // Push initial FIELD_EVERY / FIELD_ADDRS4 / FIELD_PLACE declarations asynchronously.
        stream.notify_say();

        self.logger.log(format!(
            "TCP/TLS connected session={} rtt={}ms look={} pq={} sni={}",
            link.id(),
            hs_rtt.as_millis(),
            if cfg.is_look_tls() { "tls" } else { "none" },
            if link.secured() { "ml-kem-768" } else { "off" },
            if cfg.effective_look_name().is_empty() {
                "none"
            } else {
                cfg.effective_look_name()
            }
        ));
        Ok(())
    }

    fn on_stream_disconnected(self: &Arc<Self>, reason: String) {
        let initial_wait_ms = {
            let mut st = self.state.lock();
            if let (ActiveTransport::Stream(_), Some(ref l)) = (&st.transport, &st.link) {
                let (late, answers) = l.lateness();
                st.stream_late = late;
                st.stream_answers = answers;
            }
            // Immediate reconnect (0ms) for sessions that carried traffic >= 200ms (`relay/stream.go:785`).
            let age = st.stream_began.map_or(Duration::ZERO, |t| t.elapsed());
            if age >= Duration::from_millis(200) {
                0
            } else {
                200
            }
        };
        self.logger.log(format!("TCP/TLS disconnected ({reason})"));
        self.trigger_reconnect(reason, false, initial_wait_ms, false);
    }

    fn retire_old_transport(&self, old: ActiveTransport) {
        match old {
            ActiveTransport::None => {}
            ActiveTransport::Udp(w) => {
                self.rt.spawn(async move {
                    tokio::time::sleep(Duration::from_secs(2)).await;
                    w.close();
                });
            }
            ActiveTransport::FakeTcp(w) => {
                self.rt.spawn(async move {
                    tokio::time::sleep(Duration::from_secs(2)).await;
                    w.close();
                });
            }
            ActiveTransport::Stream(s) => s.close(),
        }
    }

    fn handle_inbound_batch(&self, batch: Vec<Vec<u8>>, is_stream: bool) {
        let (link, transport, running, calibrator, stream_conn, stream_token) = {
            let st = self.state.lock();
            (
                st.link.clone(),
                st.transport.clone(),
                st.running,
                st.calibrator.clone(),
                st.stream_conn.clone(),
                st.stream_token,
            )
        };
        if !running || batch.is_empty() {
            return;
        }
        let Some(link) = link else { return };

        let now = Instant::now();
        let mut any_decoded = false;
        let mut saw_progress = false;
        let mut saw_data = false;
        let mut saw_keepalive = false;
        let mut saw_stream_answer = false;
        let mut stream_bytes_down = 0u64;
        let mut stream_packets: Vec<(u8, Vec<u8>)> = Vec::new();
        let mut to_deliver = Vec::with_capacity(batch.len());
        let mut ordered = Vec::new();

        for wire in &batch {
            let Ok(events) = link.decode(wire) else {
                continue;
            };
            any_decoded = true;
            for ev in events {
                match ev {
                    LinkEvent::Data {
                        payload,
                        seq,
                        ordered: ord,
                    } => {
                        saw_progress = true;
                        saw_data = true;
                        if !is_stream && ord {
                            ordered.push((seq, payload));
                        } else {
                            to_deliver.push(payload);
                        }
                    }
                    LinkEvent::Stream { token, data, path } => {
                        saw_progress = true;
                        saw_data = true;
                        if stream_conn.is_some() && token == stream_token {
                            stream_bytes_down = stream_bytes_down.wrapping_add(data.len() as u64);
                            stream_packets.push((path, data));
                        }
                    }
                    LinkEvent::FecCfg {
                        redundancy,
                        loss_ppm,
                    } => {
                        link.set_redundancy(redundancy);
                        link.set_egress_loss(loss_ppm);
                    }
                    LinkEvent::Nack { entries } => {
                        saw_progress = true;
                        for w in link.answer_nack(&entries) {
                            Self::send_wire(&w, &transport);
                        }
                    }
                    LinkEvent::ProbeReq { gen, specs } => {
                        saw_progress = true;
                        for sp in specs {
                            for _ in 0..sp.count {
                                if let Some(w) = link.encode_probe(gen, sp.size as usize) {
                                    Self::send_wire(&w, &transport);
                                }
                            }
                        }
                    }
                    LinkEvent::ShapeCfg { win, max_wire } => {
                        saw_progress = true;
                        let _ = link.set_window(win, max_wire);
                    }
                    LinkEvent::Answer { path } => {
                        saw_progress = true;
                        if is_stream {
                            // Never write synchronously inside the TCP read loop (`relay/stream.go:185`).
                            saw_stream_answer = true;
                        } else if let Some(w) = link.tell_on(path) {
                            Self::send_wire(&w, &transport);
                        }
                    }
                    LinkEvent::Keepalive { .. } => {
                        if !is_stream {
                            saw_keepalive = true;
                        }
                    }
                    LinkEvent::Probe { gen, size } => {
                        saw_progress = true;
                        if let Some(ref cal) = calibrator {
                            if gen == 0 {
                                // Cap312 passive length-drop recalibration signal (`Lengths`).
                                self.logger.log(format!(
                                    "calibrate: peer signaled length-drop near {size}B (round 0) -> recalibrating"
                                ));
                                cal.recalibrate_now();
                            } else {
                                cal.on_probe(gen, size);
                            }
                        }
                    }
                    LinkEvent::Reply { datagrams } => {
                        saw_progress = true;
                        for w in datagrams {
                            Self::send_wire(&w, &transport);
                        }
                    }
                    LinkEvent::Carry { .. }
                    | LinkEvent::Ports { .. }
                    | LinkEvent::Hops { .. }
                    | LinkEvent::Place { .. }
                    | LinkEvent::Addrs { .. } => {
                        saw_progress = true;
                    }
                }
            }
        }

        if !any_decoded {
            return;
        }
        {
            let mut st = self.state.lock();
            st.last_rx = now;
            if stream_bytes_down > 0 {
                st.bytes_down = st.bytes_down.wrapping_add(stream_bytes_down);
                st.stream_bytes_total = st.stream_bytes_total.wrapping_add(stream_bytes_down);
                st.session_bytes_down = st.session_bytes_down.wrapping_add(stream_bytes_down);
                if st.session_bytes_down >= 8192 {
                    st.consecutive_dead_udps = 0;
                    st.consecutive_faketcp_resets = 0;
                    st.faketcp_reset_backoff_ms = 0;
                }
            }
            let echo_progress = if saw_keepalive {
                st.last_keepalive_probe_at.is_some_and(|at| {
                    now.saturating_duration_since(at) <= Duration::from_millis(2500)
                })
            } else {
                false
            };
            if echo_progress {
                st.last_keepalive_probe_at = None;
            }
            if saw_progress || echo_progress {
                st.last_progress_rx = now;
                st.tx_unanswered_since = None;
                st.last_keepalive_probe_at = None;
                st.all_dead_since = None;
            }
            if saw_data {
                st.consecutive_dead_udps = 0;
                if now.saturating_duration_since(st.last_hs) >= Duration::from_secs(15) {
                    st.consecutive_faketcp_resets = 0;
                    st.faketcp_reset_backoff_ms = 0;
                }
            }
        }
        if !stream_packets.is_empty() {
            if let Some(sc) = stream_conn {
                sc.receive_batch_on(stream_packets);
            }
        }
        if is_stream {
            if let ActiveTransport::Stream(ref s) = transport {
                if saw_stream_answer || link.is_due() {
                    s.notify_say();
                }
            }
        }
        if !ordered.is_empty() {
            let mut rb_guard = self.reorder.lock();
            if let Some(rb) = rb_guard.as_mut() {
                for (seq, payload) in ordered {
                    to_deliver.extend(rb.push(seq, payload, now));
                }
                to_deliver.extend(rb.release(now));
            } else {
                for (_, payload) in ordered {
                    to_deliver.push(payload);
                }
            }
        }
        if !to_deliver.is_empty() {
            self.deliver_down(to_deliver);
        }
        if !is_stream && self.next_active_sleep(now).is_some() {
            self.arm_active_timers();
        }
    }

    fn deliver_down(&self, packets: Vec<Vec<u8>>) {
        let mut valid = Vec::with_capacity(packets.len());
        let mut bytes = 0u64;
        for p in packets {
            if p.is_empty() || p.len() > 4096 || (p[0] >> 4) != 4 {
                continue;
            }
            bytes = bytes.wrapping_add(p.len() as u64);
            valid.push(p);
        }
        if valid.is_empty() {
            return;
        }
        {
            let mut st = self.state.lock();
            st.bytes_down = st.bytes_down.wrapping_add(bytes);
            st.session_bytes_down = st.session_bytes_down.wrapping_add(bytes);
            if st.session_bytes_down >= 8192 {
                st.consecutive_dead_udps = 0;
                st.consecutive_faketcp_resets = 0;
                st.faketcp_reset_backoff_ms = 0;
            }
        }
        let cb = self.deliver.lock().clone();
        if let Some(cb) = cb {
            cb(valid);
        }
    }

    /// Delivers synthetic TCP segments from `LocalTCPBridge` to TUN without double-counting `bytes_down`
    /// (stream payload bytes are already tallied on inbound `LinkEvent::Stream` frames).
    fn deliver_from_bridge(&self, packets: Vec<Vec<u8>>) {
        if packets.is_empty() {
            return;
        }
        let cb = self.deliver.lock().clone();
        if let Some(cb) = cb {
            cb(packets);
        }
    }

    fn send_wire(wire: &[u8], tr: &ActiveTransport) {
        let _ = Self::send_wire_bool(wire, tr);
    }

    fn send_wire_bool(wire: &[u8], tr: &ActiveTransport) -> bool {
        match tr {
            ActiveTransport::Udp(w) => w.send(wire),
            ActiveTransport::FakeTcp(w) => w.send(wire),
            ActiveTransport::Stream(s) => {
                s.send(wire.to_vec());
                true
            }
            ActiveTransport::None => false,
        }
    }

    /// Computes the next sleep duration for the 2-gear datagram (UDP / Fake-TCP) active loop,
    /// or `None` when completely idle so the timer task parks at 0 Hz until woken by TX, RX, or
    /// coarse keepalive.
    fn next_active_sleep(&self, now: Instant) -> Option<Duration> {
        let (link, unanswered_wait, autowire_wait) = {
            let st = self.state.lock();
            if !st.running || !st.transport.is_datagram() {
                return None;
            }
            let l = st.link.as_ref()?;
            let resting = matches!(&st.transport, ActiveTransport::Udp(w) if w.is_resting());
            let unanswered = if !resting && !st.reconnecting {
                if let (Some(tx), Some(_)) = (st.last_tx, st.tx_unanswered_since) {
                    if now.saturating_duration_since(tx) < Duration::from_secs(5) {
                        let step = st
                            .failover_silent_limit_override
                            .map(|lim| (lim / 4).clamp(Duration::from_millis(25), Duration::from_millis(250)))
                            .unwrap_or(Duration::from_millis(250));
                        Some(step)
                    } else {
                        None
                    }
                } else {
                    None
                }
            } else {
                None
            };
            let aw_wait = if !st.reconnecting {
                st.auto_wire.as_ref().and_then(|aw| {
                    let period = st.autowire_tick_override.unwrap_or(AUTO_EVERY);
                    let active_phase = aw.phase() != AutoPhase::Steady;
                    let recent_traffic = st
                        .last_tx
                        .is_some_and(|tx| now.saturating_duration_since(tx) < Duration::from_secs(5))
                        || l.is_busy()
                        || l.silent();
                    if active_phase || recent_traffic {
                        let elapsed = now.saturating_duration_since(st.auto_wire_last_tick);
                        Some(period.saturating_sub(elapsed).max(Duration::from_millis(10)))
                    } else {
                        None
                    }
                })
            } else {
                None
            };
            (Arc::clone(l), unanswered, aw_wait)
        };
        let reorder_wait = self
            .reorder
            .lock()
            .as_ref()
            .and_then(|rb| rb.deadline())
            .map(|dl| dl.saturating_duration_since(now));

        let asking_or_due = link.is_asking() || link.is_due();
        let pending_fec = link.has_pending_fec() || link.has_pending_harq();
        let multipath_busy = link.is_multipath() && link.is_busy();

        let mut wait = if asking_or_due {
            Some(Duration::from_millis(10))
        } else if pending_fec || multipath_busy {
            Some(Duration::from_millis(25))
        } else {
            None
        };

        for candidate in [reorder_wait, unanswered_wait, autowire_wait].into_iter().flatten() {
            wait = Some(match wait {
                Some(cur) => cur.min(candidate),
                None => candidate,
            });
        }
        wait
    }

    fn install_timers(self: &Arc<Self>) {
        let stop_sig = Arc::new(tokio::sync::Notify::new());
        let (cfg, ka_s) = {
            let mut st = self.state.lock();
            if !st.running {
                return;
            }
            if let Some(old) = st.timer_stop.replace(Arc::clone(&stop_sig)) {
                old.notify_waiters();
            }
            (st.config.clone(), st.keepalive_s)
        };
        let Some(cfg) = cfg else { return };
        self.timers_disarmed.store(false, Ordering::SeqCst);

        // 2-gear 0 Hz idle-disarming datagram (UDP / Fake-TCP) timer loop:
        // - Active gear: runs FEC flush, HARQ NACK scan, exact ReorderBuffer release, path_probes,
        //   tell(), jittered ~2s FEC adaptation, silent/unanswered failover checks, and AutoWire.
        // - Idle gear: when `!has_pending_fast_work()`, sets `timers_disarmed = true` and parks
        //   completely on `idle_wake` / `stop` at 0 Hz (zero CPU/timer wakeups).
        {
            let me = Arc::clone(self);
            let stop = Arc::clone(&stop_sig);
            let fec_enabled = cfg.fec_enabled;
            self.rt.spawn(async move {
                let mut next_fec_adapt = Instant::now() + jittered_duration(Duration::from_secs(2));
                let mut last_failover = Instant::now();
                loop {
                    if me.is_stopped() {
                        break;
                    }
                    me.idle_timer_turns.fetch_add(1, Ordering::Relaxed);
                    me.on_fast_and_probe_tick();
                    let now = Instant::now();
                    if fec_enabled && now >= next_fec_adapt {
                        me.on_fec_adapt_tick();
                        next_fec_adapt = now + jittered_duration(Duration::from_secs(2));
                    }
                    let failover_interval = me
                        .state
                        .lock()
                        .failover_silent_limit_override
                        .map(|lim| (lim / 4).clamp(Duration::from_millis(25), Duration::from_millis(500)))
                        .unwrap_or(Duration::from_millis(500));
                    if now.saturating_duration_since(last_failover) >= failover_interval {
                        me.on_failover_tick();
                        last_failover = now;
                    }
                    me.on_autowire_tick();

                    if let Some(wait) = me.next_active_sleep(Instant::now()) {
                        let wait = wait.max(Duration::from_millis(1));
                        tokio::select! {
                            biased;
                            _ = stop.notified() => break,
                            _ = tokio::time::sleep(wait) => {}
                            _ = me.idle_wake.notified() => {}
                        }
                    } else {
                        // Dekker check-after-store to eliminate any check-then-sleep lost wakeup.
                        {
                            let mut st = me.state.lock();
                            if st.auto_wire.is_some() && st.auto_wire_idle_since.is_none() {
                                st.auto_wire_idle_since = Some(Instant::now());
                            }
                        }
                        me.timers_disarmed.store(true, Ordering::SeqCst);
                        if me.next_active_sleep(Instant::now()).is_some() {
                            me.timers_disarmed.store(false, Ordering::SeqCst);
                            continue;
                        }
                        tokio::select! {
                            biased;
                            _ = stop.notified() => break,
                            _ = me.idle_wake.notified() => {
                                me.timers_disarmed.store(false, Ordering::SeqCst);
                            }
                        }
                    }
                }
                me.timers_disarmed.store(false, Ordering::SeqCst);
            });
        }

        // ±30% jittered coarse idle-since-last-TX keepalive tick (UDP & Fake-TCP; TCP/TLS uses streamPulse).
        // Under CapBack (QUIC browser-lifecycle): 27s keepalive while streams are open; when idle
        // with zero open streams, let UDP flows retire cleanly at 29s instead of sending keepalives!
        if ka_s > 0.0 {
            let me = Arc::clone(self);
            let stop = Arc::clone(&stop_sig);
            let base_period = Duration::from_secs_f64(ka_s.max(1.0));
            self.rt.spawn(async move {
                let mut cur_period = jittered_duration(base_period);
                loop {
                    let (rem, cap_back, faketcp_look) = {
                        let st = me.state.lock();
                        let back = matches!(&st.transport, ActiveTransport::Udp(w) if w.cap_back_active());
                        let ft_look = matches!(&st.transport, ActiveTransport::FakeTcp(_))
                            && st.config.as_ref().is_some_and(|c| !c.look.trim().is_empty())
                            && base_period >= Duration::from_secs(15);
                        let eff_period = if back {
                            CAP_BACK_FLOW_SAYS
                        } else if ft_look {
                            FAKE_TCP_LOOK_KEEPALIVE
                        } else {
                            cur_period
                        };
                        let anchor = st.last_tx.unwrap_or(st.started_at);
                        let elapsed = Instant::now().saturating_duration_since(anchor);
                        (eff_period.saturating_sub(elapsed), back, ft_look)
                    };
                    if !rem.is_zero() {
                        tokio::select! {
                            biased;
                            _ = stop.notified() => break,
                            _ = tokio::time::sleep(rem) => {}
                        }
                    }
                    if me.is_stopped() {
                        break;
                    }
                    let action = {
                        let mut st = me.state.lock();
                        if !st.running {
                            break;
                        }
                        let anchor = st.last_tx.unwrap_or(st.started_at);
                        let now = Instant::now();
                        let back = matches!(&st.transport, ActiveTransport::Udp(w) if w.cap_back_active());
                        let ft_look = matches!(&st.transport, ActiveTransport::FakeTcp(_))
                            && st.config.as_ref().is_some_and(|c| !c.look.trim().is_empty())
                            && base_period >= Duration::from_secs(15);
                        let eff_period = if back {
                            CAP_BACK_FLOW_SAYS
                        } else if ft_look {
                            FAKE_TCP_LOOK_KEEPALIVE
                        } else {
                            cur_period
                        };
                        let open_streams = st
                            .stream_conn
                            .as_ref()
                            .filter(|sc| !sc.is_closed())
                            .map_or(0, |sc| sc.open_stream_count());
                        if now.saturating_duration_since(anchor) >= eff_period {
                            if back && open_streams == 0 {
                                // Browser idle lifecycle: do NOT keepalive an empty QUIC flow!
                                // Let it retire at 29s while keeping session alive up to 24h.
                                if now.saturating_duration_since(anchor) >= CAP_BACK_FLOW_OVER {
                                    if let ActiveTransport::Udp(ref w) = st.transport {
                                        w.retire_idle_flows();
                                    }
                                }
                                None
                            } else if st.transport.is_datagram() {
                                Self::note_tx_locked(&mut st, now);
                                st.last_keepalive_probe_at = Some(now);
                                Some((st.link.clone(), st.transport.clone()))
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    };
                    if let Some((Some(l), tr)) = action {
                        if tr.is_datagram() {
                            Self::send_wire(&l.keepalive(), &tr);
                            me.arm_active_timers();
                            cur_period = if cap_back {
                                CAP_BACK_FLOW_SAYS
                            } else if faketcp_look {
                                FAKE_TCP_LOOK_KEEPALIVE
                            } else {
                                jittered_duration(base_period)
                            };
                        }
                    } else if cap_back {
                        tokio::select! {
                            biased;
                            _ = stop.notified() => break,
                            _ = tokio::time::sleep(Duration::from_secs(2)) => {}
                        }
                    } else {
                        cur_period = jittered_duration(base_period);
                    }
                }
            });
        }
    }

    fn on_fast_and_probe_tick(self: &Arc<Self>) {
        let (link, tr, cfg, announced_id, tick) = {
            let mut st = self.state.lock();
            st.ack_tick_count = st.ack_tick_count.wrapping_add(1);
            (
                st.link.clone(),
                st.transport.clone(),
                st.config.clone(),
                st.announced_harq_link_id,
                st.ack_tick_count,
            )
        };
        if !tr.is_datagram() {
            return;
        }
        let (Some(link), Some(cfg)) = (link, cfg) else {
            return;
        };

        if cfg.fec_enabled {
            for w in link.flush() {
                Self::send_wire(&w, &tr);
            }
            if cfg.fec_harq && announced_id != link.id() {
                if let Some(pkt) = link.encode_fec_keep(cfg.fec_min, false) {
                    Self::send_wire(&pkt, &tr);
                }
                self.state.lock().announced_harq_link_id = link.id();
            }
            for w in link.nack_scan() {
                Self::send_wire(&w, &tr);
            }
        }

        let flushed = {
            let mut rb = self.reorder.lock();
            rb.as_mut()
                .map(|b| b.release(Instant::now()))
                .unwrap_or_default()
        };
        if !flushed.is_empty() {
            self.deliver_down(flushed);
        }

        if matches!(tr, ActiveTransport::Udp(_)) {
            for w in link.path_probes() {
                Self::send_wire(&w, &tr);
            }
        }
        for w in link.tell() {
            Self::send_wire(&w, &tr);
        }
        let vanished = link.take_vanished();
        if vanished > 0 {
            if let Some(pkt) = link.encode_probe_recalibrate(vanished) {
                Self::send_wire(&pkt, &tr);
            }
            if let Some(cal) = self.state.lock().calibrator.clone() {
                cal.recalibrate_now();
            }
        }
        let resting = matches!(&tr, ActiveTransport::Udp(w) if w.is_resting());
        if !resting && link.silent() {
            match tr {
                ActiveTransport::Udp(_) => {
                    self.on_udp_silent("UDP statistical silence (all paths unanswered)");
                }
                ActiveTransport::FakeTcp(_) => {
                    self.on_faketcp_disconnected("Fake-TCP statistical silence".into());
                }
                _ => {}
            }
            return;
        }
        if matches!(tr, ActiveTransport::Udp(_)) && link.is_multipath() && tick.is_multiple_of(400) {
            let desc = link
                .paths_snapshot()
                .iter()
                .map(|p| {
                    let star = if p.active { "*" } else { "" };
                    if p.dead {
                        format!("{}{} dead", p.id, star)
                    } else if let Some(loss) = p.loss {
                        format!("{}{} {:.1}% {}ms", p.id, star, loss * 100.0, p.rtt_ms)
                    } else {
                        format!("{}{} measuring", p.id, star)
                    }
                })
                .collect::<Vec<_>>()
                .join(" | ");
            let changed = {
                let mut st = self.state.lock();
                if st.last_paths_desc == desc {
                    false
                } else {
                    st.last_paths_desc = desc.clone();
                    true
                }
            };
            if changed {
                self.logger.log(format!("paths: {desc}"));
            }
        }
    }

    fn on_udp_silent(self: &Arc<Self>, reason: &str) {
        let now = Instant::now();
        let has_faketcp = self.has_faketcp_dialer();
        let decision = {
            let mut st = self.state.lock();
            if !st.running || st.reconnecting || !matches!(st.transport, ActiveTransport::Udp(_)) {
                return;
            }
            let Some(cfg) = st.config.clone() else {
                return;
            };
            if now.saturating_duration_since(st.last_hs).as_secs_f64() > 30.0 {
                st.consecutive_dead_udps = 1;
            } else {
                st.consecutive_dead_udps += 1;
            }
            st.all_dead_since = None;
            let mode = cfg.transport.to_ascii_lowercase();
            let switch_faketcp = mode == "faketcp-auto" && has_faketcp;
            let escalate_stream =
                (mode == "auto" || (mode == "faketcp-auto" && !has_faketcp))
                    && st.consecutive_dead_udps >= 2;
            (switch_faketcp, escalate_stream)
        };
        let (switch_faketcp, escalate_stream) = decision;
        if switch_faketcp {
            self.logger
                .log(format!("{reason} (faketcp-auto) -> switching to Fake-TCP"));
            self.trigger_reconnect(reason.to_string(), false, 0, true);
        } else if escalate_stream {
            self.logger
                .log(format!("{reason} (repeat in auto mode) -> escalating to TCP/TLS"));
            self.trigger_reconnect(reason.to_string(), true, 0, false);
        } else {
            self.logger
                .log(format!("{reason} -> make-before-break UDP reconnect"));
            self.trigger_reconnect(reason.to_string(), false, 0, false);
        }
    }

    fn on_fec_adapt_tick(&self) {
        let (link, tr, cfg) = {
            let st = self.state.lock();
            (st.link.clone(), st.transport.clone(), st.config.clone())
        };
        if !tr.is_datagram() {
            return;
        }
        let (Some(link), Some(cfg)) = (link, cfg) else {
            return;
        };

        let now = Instant::now();
        let cur_syms = link.symbols_arrived();
        let (got, of) = link.arrived();
        let rebuilt = link.rebuilt_count();
        let calm_wait = Duration::from_millis(60);

        let (should_report, level) = {
            let mut st = self.state.lock();
            if st.last_fec_link_id != link.id() {
                st.last_fec_link_id = link.id();
                st.last_fec_symbols = 0;
                st.calm_fec = CalmFecState::default();
            }
            if cur_syms == st.last_fec_symbols {
                if st.calm_fec.stirred(got, of, rebuilt, now, calm_wait, cfg.fec_target) {
                    (true, 0)
                } else {
                    (false, st.calm_fec.level)
                }
            } else {
                st.last_fec_symbols = cur_syms;
                let mut lv = st.calm_fec.look(got, of, rebuilt, now, calm_wait, cfg.fec_target);
                if cfg.fec_min > 0 {
                    lv = 0;
                }
                (true, lv)
            }
        };
        if !should_report {
            return;
        }

        let (r, loss, symbols, k) =
            link.adapt_redundancy(cfg.fec_gen, cfg.fec_min, cfg.fec_max, cfg.fec_target);
        let loss_ppm = (loss * 1_000_000.0) as usize;
        let maybe_pkt = if level == CalmFecState::LEVEL_REST {
            link.encode_fec_rest(cfg.fec_min)
        } else if symbols == 0 {
            link.encode_fec_keep(cfg.fec_min, level == CalmFecState::LEVEL_WIDE)
        } else if level == CalmFecState::LEVEL_WIDE {
            link.encode_fec_wide(r, loss_ppm)
        } else {
            link.encode_fec_cfg(r, loss_ppm)
        };
        if let Some(pkt) = maybe_pkt {
            Self::send_wire(&pkt, &tr);
        }

        let log_line = {
            let mut st = self.state.lock();
            // Do NOT arm `tx_unanswered_since` on advisory one-way FECCFG telemetry so idle
            // sessions disarm cleanly to 0 Hz without false silence triggers.
            st.last_tx = Some(now);
            st.fec_adapt_rounds += 1;
            if r == st.fec_last_r && st.fec_adapt_rounds < 10 {
                None
            } else {
                st.fec_last_r = r;
                st.fec_adapt_rounds = 0;
                if st.fec_log_link_id != link.id() {
                    st.fec_log_link_id = link.id();
                    st.fec_log_sources = 0;
                    st.fec_log_repairs = 0;
                }
                let (_, sources, repairs, peer_red, answered) = link.repair_stats();
                let ds = sources.wrapping_sub(st.fec_log_sources);
                let dr = repairs.wrapping_sub(st.fec_log_repairs);
                st.fec_log_sources = sources;
                st.fec_log_repairs = repairs;
                let ovh = if ds > 0 { 100.0 * (dr as f64) / (ds as f64) } else { 0.0 };
                Some(format!(
                    "fec: inbound {:.2}% ({symbols} syms, ~{k}/gen) -> ask {r}/gen | egress overhead {ovh:.1}% (peer asks {peer_red}) | harq: {} nacks, {answered} ans",
                    loss * 100.0,
                    link.nack_count()
                ))
            }
        };
        if let Some(line) = log_line {
            self.logger.log(line);
        }
    }

    fn on_failover_tick(self: &Arc<Self>) {
        let now = Instant::now();
        let has_faketcp = self.has_faketcp_dialer();
        let action = {
            let mut st = self.state.lock();
            if !st.running || st.reconnecting || !st.transport.is_datagram() {
                return;
            }
            if matches!(&st.transport, ActiveTransport::Udp(w) if w.is_resting()) {
                st.all_dead_since = None;
                return;
            }
            let (Some(link), Some(cfg), Some(tx)) =
                (st.link.clone(), st.config.clone(), st.last_tx)
            else {
                return;
            };
            let is_faketcp = matches!(st.transport, ActiveTransport::FakeTcp(_));
            if now.saturating_duration_since(tx) >= Duration::from_secs(5) {
                st.all_dead_since = None;
                st.tx_unanswered_since = None;
                return;
            }
            let hs_age = now.saturating_duration_since(st.last_hs).as_secs_f64();
            let is_startup = hs_age < 25.0 && st.session_bytes_down < 16384;
            let silent_limit = st.failover_silent_limit_override.unwrap_or_else(|| {
                if is_startup {
                    Duration::from_secs(6)
                } else {
                    Duration::from_secs(8)
                }
            });
            let dead_limit = if is_startup { 3.5 } else { 4.0 };

            let mut reason = None;
            let mut probe_to_send: Option<(Arc<TsubasaLink>, ActiveTransport)> = None;
            if let Some(unanswered_since) = st.tx_unanswered_since {
                let unanswered_for = now.saturating_duration_since(unanswered_since);
                if unanswered_for >= silent_limit.mul_f64(0.45) && st.last_keepalive_probe_at.is_none() {
                    st.last_keepalive_probe_at = Some(now);
                    probe_to_send = Some((Arc::clone(&link), st.transport.clone()));
                }
                if unanswered_for > silent_limit {
                    let label = if is_faketcp { "Fake-TCP" } else { "UDP" };
                    reason = Some(format!(
                        "{label} uplink silent {:.1}s (unanswered)",
                        unanswered_for.as_secs_f64()
                    ));
                }
            }
            if !is_faketcp && link.is_multipath() && link.all_paths_dead() {
                let since = *st.all_dead_since.get_or_insert(now);
                if now.saturating_duration_since(since).as_secs_f64() >= dead_limit && reason.is_none() {
                    reason = Some(format!("all UDP tracks dead >= {dead_limit:.1}s"));
                }
            } else {
                st.all_dead_since = None;
            }

            let Some(reason) = reason else {
                if let Some((l, tr)) = probe_to_send {
                    drop(st);
                    Self::send_wire(&l.keepalive(), &tr);
                }
                return;
            };

            st.all_dead_since = None;
            st.tx_unanswered_since = None;
            st.last_keepalive_probe_at = None;
            let mode = cfg.transport.to_ascii_lowercase();

            if is_faketcp {
                if hs_age > 30.0 && st.session_bytes_down >= 8192 {
                    st.consecutive_faketcp_resets = 1;
                    st.faketcp_reset_backoff_ms = 250;
                } else {
                    st.consecutive_faketcp_resets += 1;
                    st.faketcp_reset_backoff_ms = if st.faketcp_reset_backoff_ms == 0 {
                        250
                    } else {
                        (st.faketcp_reset_backoff_ms * 2).min(2000)
                    };
                }
                let escalate = mode == "faketcp-auto" && st.consecutive_faketcp_resets >= 2;
                if escalate {
                    if let Some(ref mut aw) = st.auto_wire {
                        if aw.is_faketcp() {
                            aw.switch_failed();
                        }
                    }
                }
                (reason, escalate, !escalate)
            } else {
                if hs_age > 30.0 {
                    st.consecutive_dead_udps = 1;
                } else {
                    st.consecutive_dead_udps += 1;
                }
                let switch_faketcp = mode == "faketcp-auto" && has_faketcp;
                let escalate = (mode == "auto" || (mode == "faketcp-auto" && !has_faketcp))
                    && st.consecutive_dead_udps >= 2;
                (reason, escalate, switch_faketcp)
            }
        };

        let (reason, escalate_stream, prefer_faketcp) = action;
        if escalate_stream {
            self.logger
                .log(format!("{reason} (repeat in auto mode) -> escalating to TCP/TLS"));
            self.trigger_reconnect(reason, true, 0, false);
        } else if prefer_faketcp {
            self.logger
                .log(format!("{reason} -> make-before-break Fake-TCP reconnect"));
            self.trigger_reconnect(reason, false, 0, true);
        } else {
            self.logger
                .log(format!("{reason} -> make-before-break UDP reconnect"));
            self.trigger_reconnect(reason, false, 0, false);
        }
    }

    fn on_autowire_tick(self: &Arc<Self>) {
        let now = Instant::now();
        let act = {
            let mut st = self.state.lock();
            if !st.running || st.reconnecting || !st.transport.is_datagram() {
                return;
            }
            let Some(link) = st.link.clone() else {
                return;
            };
            let period = st.autowire_tick_override.unwrap_or(AUTO_EVERY);
            let idle_since = st.auto_wire_idle_since.take();
            let last_tick = st.auto_wire_last_tick;
            let elapsed = now.saturating_duration_since(last_tick);
            let is_silent = link.silent();
            let bytes = st.bytes_up.wrapping_add(st.bytes_down);
            let streams = st.stream_bytes_total;
            let rtt_s = if link.min_rtt_s() > 0.0 {
                link.min_rtt_s()
            } else {
                link.last_rtt_s()
            };
            let rtt = if rtt_s > 0.0 {
                Duration::from_secs_f64(rtt_s)
            } else {
                Duration::ZERO
            };
            let lossy = link.inbound_loss() >= 0.02;
            let probe_up = st.auto_wire_probe_up;

            if let Some(idle_at) = idle_since {
                let paused = now.saturating_duration_since(idle_at);
                if let Some(ref mut aw) = st.auto_wire {
                    if !paused.is_zero() {
                        aw.pause(paused);
                    }
                }
                st.auto_wire_last_tick = now;
                return;
            }
            let Some(phase) = st.auto_wire.as_ref().map(AutoWire::phase) else {
                return;
            };
            let urgent = phase == AutoPhase::Steady && is_silent;
            if elapsed < period && !urgent {
                return;
            }
            st.auto_wire_last_tick = now;

            let a = st.auto_wire.as_mut().map_or(AutoAct::None, |aw| {
                aw.step(AutoIn {
                    bytes,
                    streams,
                    took: elapsed.max(Duration::from_millis(1)),
                    rtt,
                    lossy,
                    silent: is_silent,
                    back: false,
                    probe_up,
                })
            });
            match a {
                AutoAct::StartProbe => {
                    st.auto_wire_probe_up = true;
                }
                AutoAct::StopProbe => {
                    st.auto_wire_probe_up = false;
                }
                _ => {}
            }
            a
        };

        match act {
            AutoAct::ToFakeTcp => {
                self.logger
                    .log("faketcp-auto: AutoWire switching to Fake-TCP");
                self.trigger_reconnect(
                    "faketcp-auto switch to Fake-TCP".into(),
                    false,
                    0,
                    true,
                );
            }
            AutoAct::ToUdp => {
                self.logger.log("faketcp-auto: AutoWire returning to UDP");
                self.trigger_reconnect(
                    "faketcp-auto return to UDP".into(),
                    false,
                    0,
                    false,
                );
            }
            AutoAct::None | AutoAct::StartProbe | AutoAct::StopProbe => {}
        }
    }

    fn trigger_reconnect(
        self: &Arc<Self>,
        reason: String,
        prefer_stream: bool,
        settle_ms: u64,
        prefer_faketcp: bool,
    ) {
        let snap = {
            let mut st = self.state.lock();
            if !st.running || st.reconnecting {
                return;
            }
            let (Some(cfg), Some(ep), Some(psk)) =
                (st.config.clone(), st.endpoint.clone(), st.psk.clone())
            else {
                return;
            };
            st.reconnecting = true;
            st.pending_path_change = false;
            (
                cfg,
                ep,
                psk,
                st.shaper.clone(),
                st.hop_range,
                st.hop_interval_s,
                st.path_generation,
            )
        };
        let (cfg, ep, psk, shaper, hop_range, hop_interval, initial_gen) = snap;
        let me = Arc::clone(self);

        self.rt.spawn(async move {
            struct Guard(Arc<TsubasaEngine>);
            impl Drop for Guard {
                fn drop(&mut self) {
                    let pending_reason = {
                        let mut st = self.0.state.lock();
                        st.reconnecting = false;
                        st.pending_path_change = false;
                        let r = st.pending_faketcp_disconnect_reason.take();
                        if st.running { r } else { None }
                    };
                    if let Some(reason) = pending_reason {
                        let eng = Arc::clone(&self.0);
                        self.0.rt.spawn(async move {
                            eng.on_faketcp_disconnected(reason);
                        });
                    }
                }
            }
            let _guard = Guard(Arc::clone(&me));

            if settle_ms > 0 {
                tokio::time::sleep(Duration::from_millis(settle_ms)).await;
            }
            let mut cur_gen = initial_gen;
            let mut backoff_ms = 200u64;
            let mode = cfg.transport.to_ascii_lowercase();
            let look_is_tls = cfg.look.trim().eq_ignore_ascii_case("tls");
            let has_faketcp = me.has_faketcp_dialer();
            let mut try_stream_first =
                prefer_stream && (mode == "auto" || mode == "faketcp-auto");
            let mut try_faketcp_first = prefer_faketcp && has_faketcp;
            let mut udp_fails = 0usize;

            while !me.is_stopped() {
                let latest_gen = {
                    let mut st = me.state.lock();
                    st.pending_path_change = false;
                    st.path_generation
                };
                if latest_gen != cur_gen {
                    cur_gen = latest_gen;
                    backoff_ms = 200;
                    udp_fails = 0;
                    try_stream_first = false;
                    tokio::time::sleep(Duration::from_millis(250)).await;
                }

                let attempt_gen = cur_gen;
                let me_c = Arc::clone(&me);
                let cancel_fn: Arc<dyn Fn() -> bool + Send + Sync> = Arc::new(move || {
                    let st = me_c.state.lock();
                    !st.running || st.path_generation != attempt_gen
                });

                let res: Result<(), TsubasaEngineError> = match mode.as_str() {
                    "tcp" => me.establish_stream(&ep, &psk, &cfg).await,
                    "udp" => {
                        if look_is_tls {
                            me.establish_stream(&ep, &psk, &cfg).await
                        } else {
                            me.establish_udp(
                                &ep,
                                &psk,
                                &cfg,
                                shaper.clone(),
                                hop_range,
                                hop_interval,
                                3.5,
                                Some(cancel_fn),
                            )
                            .await
                        }
                    }
                    "faketcp" => {
                        if has_faketcp {
                            match me
                                .establish_faketcp(&ep, &psk, &cfg, 3.5, Some(cancel_fn))
                                .await
                            {
                                Ok(()) => Ok(()),
                                Err(FakeTcpDialError::DriverUnavailable(msg)) => {
                                    me.logger.log(format!(
                                        "reconnect: WinDivert 驱动不可用 ({msg})，回落至 UDP / TCP-TLS"
                                    ));
                                    me.establish_udp_or_stream_fallback(
                                        &ep,
                                        &psk,
                                        &cfg,
                                        shaper.clone(),
                                        hop_range,
                                        hop_interval,
                                        look_is_tls,
                                        "reconnect faketcp fallback",
                                    )
                                    .await
                                }
                                Err(FakeTcpDialError::Engine(e)) => Err(e),
                            }
                        } else {
                            me.establish_udp_or_stream_fallback(
                                &ep,
                                &psk,
                                &cfg,
                                shaper.clone(),
                                hop_range,
                                hop_interval,
                                look_is_tls,
                                "reconnect faketcp fallback",
                            )
                            .await
                        }
                    }
                    "faketcp-auto" => {
                        if try_stream_first {
                            match me.establish_stream(&ep, &psk, &cfg).await {
                                Ok(()) => Ok(()),
                                Err(e @ TsubasaEngineError::UnsupportedVersion { .. }) => Err(e),
                                Err(e) => {
                                    if me.is_stopped() {
                                        return;
                                    }
                                    me.logger.log(format!(
                                        "reconnect: faketcp-auto TCP/TLS fallback failed ({e}), retrying UDP"
                                    ));
                                    try_stream_first = false;
                                    if look_is_tls {
                                        Err(e)
                                    } else {
                                        me.establish_udp(
                                            &ep,
                                            &psk,
                                            &cfg,
                                            shaper.clone(),
                                            hop_range,
                                            hop_interval,
                                            3.5,
                                            Some(cancel_fn),
                                        )
                                        .await
                                    }
                                }
                            }
                        } else if try_faketcp_first {
                            match me
                                .establish_faketcp(&ep, &psk, &cfg, 3.5, Some(Arc::clone(&cancel_fn)))
                                .await
                            {
                                Ok(()) => Ok(()),
                                Err(FakeTcpDialError::Engine(
                                    e @ TsubasaEngineError::UnsupportedVersion { .. },
                                )) => Err(e),
                                Err(fe) => {
                                    if me.is_stopped() {
                                        return;
                                    }
                                    if let Some(ref mut aw) = me.state.lock().auto_wire {
                                        aw.switch_failed();
                                    }
                                    try_faketcp_first = false;
                                    me.logger.log(format!(
                                        "reconnect: faketcp-auto Fake-TCP failed ({fe}), trying UDP/TCP-TLS"
                                    ));
                                    if look_is_tls {
                                        me.establish_stream(&ep, &psk, &cfg).await
                                    } else {
                                        match me
                                            .establish_udp(
                                                &ep,
                                                &psk,
                                                &cfg,
                                                shaper.clone(),
                                                hop_range,
                                                hop_interval,
                                                3.5,
                                                Some(cancel_fn),
                                            )
                                            .await
                                        {
                                            Ok(()) => Ok(()),
                                            Err(e @ TsubasaEngineError::UnsupportedVersion { .. }) => {
                                                Err(e)
                                            }
                                            Err(_) => {
                                                if me.is_stopped() {
                                                    return;
                                                }
                                                me.establish_stream(&ep, &psk, &cfg).await
                                            }
                                        }
                                    }
                                }
                            }
                        } else if look_is_tls {
                            if has_faketcp {
                                match me
                                    .establish_faketcp(&ep, &psk, &cfg, 3.5, Some(cancel_fn))
                                    .await
                                {
                                    Ok(()) => Ok(()),
                                    Err(FakeTcpDialError::Engine(
                                        e @ TsubasaEngineError::UnsupportedVersion { .. },
                                    )) => Err(e),
                                    Err(_) => me.establish_stream(&ep, &psk, &cfg).await,
                                }
                            } else {
                                me.establish_stream(&ep, &psk, &cfg).await
                            }
                        } else {
                            match me
                                .establish_udp(
                                    &ep,
                                    &psk,
                                    &cfg,
                                    shaper.clone(),
                                    hop_range,
                                    hop_interval,
                                    3.5,
                                    Some(Arc::clone(&cancel_fn)),
                                )
                                .await
                            {
                                Ok(()) => Ok(()),
                                Err(e @ TsubasaEngineError::UnsupportedVersion { .. }) => Err(e),
                                Err(_) => {
                                    if me.is_stopped() {
                                        return;
                                    }
                                    if me.state.lock().path_generation != attempt_gen {
                                        continue;
                                    }
                                    if has_faketcp {
                                        match me
                                            .establish_faketcp(&ep, &psk, &cfg, 3.5, Some(cancel_fn))
                                            .await
                                        {
                                            Ok(()) => Ok(()),
                                            Err(FakeTcpDialError::Engine(
                                                e @ TsubasaEngineError::UnsupportedVersion { .. },
                                            )) => Err(e),
                                            Err(_) => {
                                                if me.is_stopped() {
                                                    return;
                                                }
                                                me.establish_stream(&ep, &psk, &cfg).await
                                            }
                                        }
                                    } else {
                                        me.establish_stream(&ep, &psk, &cfg).await
                                    }
                                }
                            }
                        }
                    }
                    _ => {
                        if look_is_tls {
                            me.establish_stream(&ep, &psk, &cfg).await
                        } else if try_stream_first {
                            match me.establish_stream(&ep, &psk, &cfg).await {
                                Ok(()) => Ok(()),
                                Err(e @ TsubasaEngineError::UnsupportedVersion { .. }) => Err(e),
                                Err(e) => {
                                    if me.is_stopped() {
                                        return;
                                    }
                                    me.logger.log(format!(
                                        "reconnect: TCP/TLS failed ({e}), retrying UDP"
                                    ));
                                    try_stream_first = false;
                                    me.establish_udp(
                                        &ep,
                                        &psk,
                                        &cfg,
                                        shaper.clone(),
                                        hop_range,
                                        hop_interval,
                                        3.5,
                                        Some(cancel_fn),
                                    )
                                    .await
                                }
                            }
                        } else {
                            match me
                                .establish_udp(
                                    &ep,
                                    &psk,
                                    &cfg,
                                    shaper.clone(),
                                    hop_range,
                                    hop_interval,
                                    3.5,
                                    Some(cancel_fn),
                                )
                                .await
                            {
                                Ok(()) => Ok(()),
                                Err(e @ TsubasaEngineError::UnsupportedVersion { .. }) => Err(e),
                                Err(e) => {
                                    if me.is_stopped() {
                                        return;
                                    }
                                    if me.state.lock().path_generation != attempt_gen {
                                        continue;
                                    }
                                    udp_fails += 1;
                                    if udp_fails < 2 {
                                        Err(e)
                                    } else {
                                        me.logger.log(format!(
                                            "reconnect: UDP failed twice ({e}), trying TCP/TLS"
                                        ));
                                        me.establish_stream(&ep, &psk, &cfg).await
                                    }
                                }
                            }
                        }
                    }
                };

                match res {
                    Ok(()) => {
                        let needs_another = {
                            let st = me.state.lock();
                            st.pending_path_change || st.path_generation != attempt_gen
                        };
                        if needs_another {
                            me.logger
                                .log("path changed during reconnect -> refreshing on newest interface");
                            continue;
                        }
                        me.install_timers();
                        me.logger.log(format!("reconnected ({reason})"));
                        return;
                    }
                    Err(TsubasaEngineError::UnsupportedVersion { peer_min, peer_max }) => {
                        me.logger.log(format!(
                            "reconnect aborted: Wire v2 version mismatch (server supports v{peer_min}..=v{peer_max})"
                        ));
                        return;
                    }
                    Err(e) => {
                        if me.is_stopped() {
                            return;
                        }
                        if me.state.lock().path_generation != attempt_gen {
                            continue;
                        }
                        me.logger
                            .log(format!("reconnect failed ({e}), retrying in {backoff_ms}ms"));
                        tokio::time::sleep(Duration::from_millis(backoff_ms)).await;
                        backoff_ms = (backoff_ms * 2).min(6000);
                    }
                }
            }
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::crypto::{TsubasaResponder, CAPABILITIES};
    use crate::faketcp::{FakeTcpEndpoint, FLAG_RST};
    use crate::transport::encode_hex;
    use crate::transport::faketcp::{FakeTcpTransport, RawFakeTcpOpenError, RawFakeTcpOpener, RawFakeTcpSocket};
    use std::sync::atomic::AtomicUsize;
    use std::sync::mpsc;

    fn make_ipv4_udp_pkt(payload: &[u8]) -> Vec<u8> {
        let total = 20 + payload.len();
        let mut p = vec![0u8; total];
        p[0] = 0x45;
        p[2..4].copy_from_slice(&(total as u16).to_be_bytes());
        p[9] = 17;
        p[12..16].copy_from_slice(&[10, 9, 0, 42]);
        p[16..20].copy_from_slice(&[1, 1, 1, 1]);
        p[20..].copy_from_slice(payload);
        p
    }

    fn base_cfg(server: &str, psk: &[u8; 32], transport: &str) -> TunnelConfig {
        TunnelConfig {
            name: "test".into(),
            server: server.into(),
            psk_hex: encode_hex(psk),
            tun_addr: "10.9.0.42/24".into(),
            tun_mtu: 1280,
            transport: transport.into(),
            tcp_sni: String::new(),
            tcp_insecure: true,
            port_hop: String::new(),
            port_hop_interval: "120s".into(),
            paths: 1,
            obfs_enabled: false,
            obfs_prefix: "none".into(),
            fec_enabled: false,
            fec_gen: 16,
            fec_min: 0,
            fec_max: 4,
            fec_target: 0.001,
            fec_harq: false,
            reorder: false,
            keepalive: "25s".into(),
            dns: vec!["1.1.1.1".into()],
            max_wire: 1360,
            routing_policy: "rule".into(),
            look: String::new(),
            look_name: String::new(),
            enable_pq: false,
            fake_tcp_port: 0,
            also: String::new(),
            allow_http3: false,
        }
    }

    /// Spawns a real loopback UDP Tsubasa responder echoing data & answering keepalives/reports.
    async fn spawn_loopback_udp_server(
        psk: [u8; 32],
        blackhole: Arc<AtomicBool>,
    ) -> (u16, Arc<tokio::sync::Notify>) {
        let sock = tokio::net::UdpSocket::bind("127.0.0.1:0").await.unwrap();
        let port = sock.local_addr().unwrap().port();
        let stop = Arc::new(tokio::sync::Notify::new());
        let stop_c = Arc::clone(&stop);
        tokio::spawn(async move {
            let resp = TsubasaResponder::new(&psk, CAPABILITIES).unwrap();
            let mut srv_link: Option<TsubasaLink> = None;
            let mut buf = vec![0u8; 4096];
            loop {
                tokio::select! {
                    _ = stop_c.notified() => break,
                    res = sock.recv_from(&mut buf) => {
                        let Ok((n, from)) = res else { break };
                        if blackhole.load(Ordering::SeqCst) {
                            continue;
                        }
                        let pkt = &buf[..n];
                        if let Ok((hs_resp, sess)) = resp.accept(pkt) {
                            let _ = sock.send_to(&hs_resp, from).await;
                            let l = TsubasaLink::new(sess, DropWindow::default(), 1360, SizingPolicy::Auto).unwrap();
                            srv_link = Some(l);
                            continue;
                        }
                        if let Some(ref l) = srv_link {
                            if let Ok(evs) = l.decode(pkt) {
                                for ev in evs {
                                    match ev {
                                        LinkEvent::Data { payload, .. } => {
                                            if let Ok(wires) = l.encode(&payload) {
                                                for w in wires {
                                                    let _ = sock.send_to(&w, from).await;
                                                }
                                            }
                                        }
                                        LinkEvent::Answer { path } => {
                                            if let Some(w) = l.tell_on(path) {
                                                let _ = sock.send_to(&w, from).await;
                                            }
                                        }
                                        LinkEvent::Keepalive { .. } => {
                                            let _ = sock.send_to(&l.keepalive(), from).await;
                                        }
                                        _ => {}
                                    }
                                }
                            }
                        }
                    }
                }
            }
        });
        (port, stop)
    }

    struct PipeRawSocket {
        tx: Mutex<Option<mpsc::Sender<Vec<u8>>>>,
        rx: Mutex<mpsc::Receiver<Vec<u8>>>,
        closed: AtomicBool,
    }

    impl PipeRawSocket {
        fn pair() -> (Arc<Self>, mpsc::Sender<Vec<u8>>, mpsc::Receiver<Vec<u8>>) {
            let (c2s_tx, c2s_rx) = mpsc::channel();
            let (s2c_tx, s2c_rx) = mpsc::channel();
            (
                Arc::new(Self {
                    tx: Mutex::new(Some(c2s_tx)),
                    rx: Mutex::new(s2c_rx),
                    closed: AtomicBool::new(false),
                }),
                s2c_tx,
                c2s_rx,
            )
        }
    }

    impl RawFakeTcpSocket for PipeRawSocket {
        fn send_raw(&self, pkt: &[u8]) -> Result<(), String> {
            if self.closed.load(Ordering::Acquire) {
                return Err("closed".into());
            }
            let g = self.tx.lock();
            let Some(ref tx) = *g else {
                return Err("closed".into());
            };
            tx.send(pkt.to_vec()).map_err(|e| e.to_string())
        }

        fn recv_batch(&self, _buf: &mut [u8]) -> Result<Vec<Vec<u8>>, String> {
            let rx = self.rx.lock();
            loop {
                if self.closed.load(Ordering::Acquire) {
                    return Err("closed".into());
                }
                match rx.recv_timeout(Duration::from_millis(15)) {
                    Ok(first) => {
                        let mut out = vec![first];
                        while let Ok(m) = rx.try_recv() {
                            out.push(m);
                        }
                        return Ok(out);
                    }
                    Err(mpsc::RecvTimeoutError::Timeout) => continue,
                    Err(mpsc::RecvTimeoutError::Disconnected) => return Err("disconnected".into()),
                }
            }
        }

        fn close(&self) {
            self.closed.store(true, Ordering::Release);
            *self.tx.lock() = None;
        }
    }

    fn make_mock_faketcp_opener(
        psk: [u8; 32],
        dial_count: Arc<AtomicUsize>,
        rst_first_conn_after_data: bool,
    ) -> RawFakeTcpOpener {
        Arc::new(move |local_ip, local_port, remote_ip, remote_port| {
            let conn_idx = dial_count.fetch_add(1, Ordering::SeqCst) + 1;
            let (sock, s2c_tx, c2s_rx) = PipeRawSocket::pair();
            let psk_c = psk;
            std::thread::spawn(move || {
                let srv_ep = FakeTcpEndpoint::new(
                    remote_ip,
                    remote_port,
                    local_ip,
                    local_port,
                    0x7000_0000u32.wrapping_add(conn_idx as u32 * 0x1000),
                    true,
                );
                let resp = TsubasaResponder::new(&psk_c, CAPABILITIES).unwrap();
                let mut srv_link: Option<TsubasaLink> = None;
                let mut data_cnt = 0usize;

                while let Ok(raw) = c2s_rx.recv() {
                    if let Ok(seg) = crate::faketcp::parse_packet(&raw) {
                        if (seg.flags & FLAG_RST) != 0 {
                            break;
                        }
                    }
                    let (replies, payloads) = srv_ep.on_packet(&raw);
                    for r in replies {
                        if s2c_tx.send(r).is_err() {
                            return;
                        }
                    }
                    for p in payloads {
                        if srv_link.is_none() {
                            if let Ok((hs_resp, sess)) = resp.accept(&p) {
                                if let Some(pkt) = srv_ep.seal(&hs_resp) {
                                    let _ = s2c_tx.send(pkt);
                                }
                                srv_link = Some(
                                    TsubasaLink::new(
                                        sess,
                                        DropWindow::default(),
                                        1348,
                                        SizingPolicy::Auto,
                                    )
                                    .unwrap(),
                                );
                            }
                            continue;
                        }
                        let link = srv_link.as_ref().unwrap();
                        if let Ok(evs) = link.decode(&p) {
                            for ev in evs {
                                match ev {
                                    LinkEvent::Data { payload, .. } => {
                                        data_cnt += 1;
                                        if let Ok(wires) = link.encode(&payload) {
                                            for w in wires {
                                                if let Some(pkt) = srv_ep.seal(&w) {
                                                    let _ = s2c_tx.send(pkt);
                                                }
                                            }
                                        }
                                        if rst_first_conn_after_data && conn_idx == 1 && data_cnt == 1 {
                                            if let Some(rst) = srv_ep.reset() {
                                                let _ = s2c_tx.send(rst);
                                            }
                                            return;
                                        }
                                    }
                                    LinkEvent::Answer { path } => {
                                        if let Some(w) = link.tell_on(path) {
                                            if let Some(pkt) = srv_ep.seal(&w) {
                                                let _ = s2c_tx.send(pkt);
                                            }
                                        }
                                    }
                                    LinkEvent::Keepalive { .. } => {
                                        if let Some(pkt) = srv_ep.seal(&link.keepalive()) {
                                            let _ = s2c_tx.send(pkt);
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                }
            });
            Ok(sock as Arc<dyn RawFakeTcpSocket>)
        })
    }

    #[test]
    fn faketcp_warning_and_disconnect_gate_invariants() {
        assert!(TsubasaEngine::fake_tcp_warning("faketcp", true, "quic", "", "203.0.113.10:443").is_some());
        assert!(TsubasaEngine::fake_tcp_warning("faketcp-auto", true, "none", "", "vpn.example.com:15301").is_some());
        assert!(TsubasaEngine::fake_tcp_warning("faketcp", true, "tls", "", "203.0.113.10:443").is_none());
        assert!(TsubasaEngine::fake_tcp_warning("faketcp", true, "quic", "tls", "203.0.113.10:443").is_none());
        assert!(TsubasaEngine::fake_tcp_warning("faketcp", false, "quic", "", "203.0.113.10:443").is_none());
        assert!(TsubasaEngine::fake_tcp_warning("faketcp", true, "quic", "", "127.0.0.1:443").is_none());
        assert!(TsubasaEngine::fake_tcp_warning("faketcp", true, "quic", "", "[::1]:443").is_none());
        assert!(TsubasaEngine::fake_tcp_warning("faketcp", true, "quic", "", "localhost:443").is_none());
        assert!(TsubasaEngine::fake_tcp_warning("udp", true, "quic", "", "203.0.113.10:443").is_none());

        // Pre-arm RST is preserved by arm() and fires once; retired gate drops late signals.
        let gate1 = FakeTcpDisconnectGate::new();
        assert!(!gate1.signal("early RST"));
        assert_eq!(gate1.arm().as_deref(), Some("early RST"));
        assert!(!gate1.signal("duplicate RST"));

        let gate2 = FakeTcpDisconnectGate::new();
        assert_eq!(gate2.arm(), None);
        gate2.retire();
        assert!(!gate2.signal("retired transport RST"));
    }

    #[tokio::test]
    async fn engine_faketcp_graceful_fallback_without_driver_and_on_driver_unavailable() {
        let psk = [0x33u8; 32];
        let blackhole = Arc::new(AtomicBool::new(false));
        let (udp_port, srv_stop) = spawn_loopback_udp_server(psk, Arc::clone(&blackhole)).await;
        let server = format!("127.0.0.1:{udp_port}");

        // 1. No dialer registered (non-service / missing WinDivert) -> faketcp falls back to UDP.
        let eng = TsubasaEngine::new(tokio::runtime::Handle::current());
        let (tx, mut rx) = tokio::sync::mpsc::unbounded_channel();
        eng.start(
            base_cfg(&server, &psk, "faketcp"),
            Arc::new(move |pkts| {
                let _ = tx.send(pkts);
            }),
        )
        .await
        .expect("faketcp without driver must gracefully fall back to UDP");
        assert_eq!(eng.telemetry_snapshot().transport, "udp+bbr");
        let probe = make_ipv4_udp_pkt(b"fallback-ok-1");
        eng.push_packets(std::slice::from_ref(&probe));
        let got = tokio::time::timeout(Duration::from_secs(2), rx.recv())
            .await
            .expect("echo timeout")
            .unwrap();
        assert_eq!(got, vec![probe]);
        eng.stop();

        // 2. Registered dialer returning DriverUnavailable (e.g. ERROR_ACCESS_DENIED at runtime) -> falls back to UDP.
        let unavail_opener: RawFakeTcpOpener = Arc::new(|_, _, _, _| {
            Err(RawFakeTcpOpenError::DriverUnavailable(
                "ERROR_ACCESS_DENIED".into(),
            ))
        });
        eng.set_faketcp_dialer(Some(FakeTcpTransport::make_dialer(unavail_opener)));
        let (tx2, mut rx2) = tokio::sync::mpsc::unbounded_channel();
        eng.start(
            base_cfg(&server, &psk, "faketcp"),
            Arc::new(move |pkts| {
                let _ = tx2.send(pkts);
            }),
        )
        .await
        .expect("faketcp DriverUnavailable must gracefully fall back to UDP");
        assert_eq!(eng.telemetry_snapshot().transport, "udp+bbr");
        let probe2 = make_ipv4_udp_pkt(b"fallback-ok-2");
        eng.push_packets(std::slice::from_ref(&probe2));
        let got2 = tokio::time::timeout(Duration::from_secs(2), rx2.recv())
            .await
            .expect("echo timeout 2")
            .unwrap();
        assert_eq!(got2, vec![probe2]);
        eng.stop();

        srv_stop.notify_waiters();
    }

    #[tokio::test]
    async fn engine_faketcp_rst_disconnect_triggers_make_before_break_reconnect() {
        let psk = [0x55u8; 32];
        let dials = Arc::new(AtomicUsize::new(0));
        let opener = make_mock_faketcp_opener(psk, Arc::clone(&dials), true);

        let eng = TsubasaEngine::new(tokio::runtime::Handle::current());
        eng.set_faketcp_dialer(Some(FakeTcpTransport::make_dialer(opener)));

        let (tx, mut rx) = tokio::sync::mpsc::unbounded_channel();
        eng.start(
            base_cfg("127.0.0.1:15301", &psk, "faketcp"),
            Arc::new(move |pkts| {
                let _ = tx.send(pkts);
            }),
        )
        .await
        .expect("Fake-TCP start");

        assert_eq!(eng.telemetry_snapshot().transport, "faketcp+bbr");
        assert_eq!(dials.load(Ordering::SeqCst), 1);

        // First data packet echoes AND causes server to inject exact-seq RST on conn #1.
        let p1 = make_ipv4_udp_pkt(b"before-rst");
        eng.push_packets(std::slice::from_ref(&p1));
        let got1 = tokio::time::timeout(Duration::from_secs(2), rx.recv())
            .await
            .expect("echo before RST")
            .unwrap();
        assert_eq!(got1, vec![p1]);

        // Wait for automatic make-before-break Fake-TCP reconnect (dial #2).
        let dl = Instant::now() + Duration::from_secs(4);
        while dials.load(Ordering::SeqCst) < 2 && Instant::now() < dl {
            tokio::time::sleep(Duration::from_millis(40)).await;
        }
        assert!(
            dials.load(Ordering::SeqCst) >= 2,
            "peer RST must trigger automatic Fake-TCP reconnect"
        );
        // Allow new transport install to finish, then verify data flows on conn #2.
        tokio::time::sleep(Duration::from_millis(80)).await;
        let p2 = make_ipv4_udp_pkt(b"after-rst-reconnect");
        eng.push_packets(std::slice::from_ref(&p2));
        let got2 = tokio::time::timeout(Duration::from_secs(2), rx.recv())
            .await
            .expect("echo after RST reconnect")
            .unwrap();
        assert_eq!(got2, vec![p2]);

        let dials_before_stop = dials.load(Ordering::SeqCst);
        eng.stop();
        tokio::time::sleep(Duration::from_millis(120)).await;
        assert_eq!(
            dials.load(Ordering::SeqCst),
            dials_before_stop,
            "intentional stop() must never trigger reconnect"
        );
    }

    #[tokio::test]
    async fn engine_faketcp_silence_watchdog_probes_keepalive_and_reconnects() {
        struct BlackholeFakeWire {
            srv_link: Arc<TsubasaLink>,
            keepalives_seen: Arc<AtomicUsize>,
            closed: AtomicBool,
        }
        impl FakeTcpWireBackend for BlackholeFakeWire {
            fn shaper_overhead(&self) -> usize {
                0
            }
            fn send(&self, sealed: &[u8]) -> bool {
                if self.closed.load(Ordering::Acquire) {
                    return false;
                }
                if let Ok(evs) = self.srv_link.decode(sealed) {
                    for ev in evs {
                        if matches!(ev, LinkEvent::Keepalive { .. }) {
                            self.keepalives_seen.fetch_add(1, Ordering::SeqCst);
                        }
                    }
                }
                true
            }
            fn send_batch(&self, sealed_batch: &[Vec<u8>]) -> bool {
                for s in sealed_batch {
                    let _ = self.send(s);
                }
                true
            }
            fn close(&self) {
                self.closed.store(true, Ordering::Release);
            }
        }

        let psk = [0x66u8; 32];
        let dials = Arc::new(AtomicUsize::new(0));
        let keepalives_seen = Arc::new(AtomicUsize::new(0));
        let dials_c = Arc::clone(&dials);
        let ka_c = Arc::clone(&keepalives_seen);

        let dialer: FakeTcpDialer = Arc::new(move |params| {
            dials_c.fetch_add(1, Ordering::SeqCst);
            let caps = CAPABILITIES & !(if params.enable_pq { 0 } else { crate::crypto::CAP_PQ });
            let init = crate::crypto::TsubasaInitiator::new(&params.psk, caps).unwrap();
            let resp = TsubasaResponder::new(&params.psk, caps).unwrap();
            let (hs_resp, srv_sess) = resp.accept(&init.make_hello().unwrap()).unwrap();
            let cli_sess = init.finish(&hs_resp).unwrap();
            let cli_link = (params.make_link)(cli_sess, Duration::from_millis(10), 0, false)
                .map_err(FakeTcpDialError::Engine)?;
            let srv_link = Arc::new(
                TsubasaLink::new(srv_sess, DropWindow::default(), 1348, SizingPolicy::Auto).unwrap(),
            );
            let wire = Arc::new(BlackholeFakeWire {
                srv_link,
                keepalives_seen: Arc::clone(&ka_c),
                closed: AtomicBool::new(false),
            });
            Ok((cli_link, wire as Arc<dyn FakeTcpWireBackend>, Duration::from_millis(10)))
        });

        let eng = TsubasaEngine::new(tokio::runtime::Handle::current());
        eng.set_faketcp_dialer(Some(dialer));
        eng.set_failover_silent_limit_for_testing(Some(Duration::from_millis(500)));

        eng.start(
            base_cfg("127.0.0.1:15301", &psk, "faketcp"),
            Arc::new(|_| {}),
        )
        .await
        .expect("blackhole Fake-TCP start");
        assert_eq!(dials.load(Ordering::SeqCst), 1);

        // Push traffic periodically while the blackhole drops every reply.
        let probe = make_ipv4_udp_pkt(b"blackhole-probe");
        let dl = Instant::now() + Duration::from_secs(4);
        while dials.load(Ordering::SeqCst) < 2 && Instant::now() < dl {
            eng.push_packets(std::slice::from_ref(&probe));
            tokio::time::sleep(Duration::from_millis(100)).await;
        }
        eng.stop();

        assert!(
            keepalives_seen.load(Ordering::SeqCst) >= 1,
            "silence watchdog must emit a keepalive probe at ~45% of silent_limit"
        );
        assert!(
            dials.load(Ordering::SeqCst) >= 2,
            "silence watchdog must trigger make-before-break Fake-TCP reconnect after silent_limit"
        );
    }

    #[tokio::test]
    async fn engine_faketcp_auto_switches_from_silent_udp_to_faketcp() {
        let psk = [0x77u8; 32];
        let udp_blackhole = Arc::new(AtomicBool::new(false));
        let (udp_port, srv_stop) = spawn_loopback_udp_server(psk, Arc::clone(&udp_blackhole)).await;
        let server = format!("127.0.0.1:{udp_port}");

        let faketcp_dials = Arc::new(AtomicUsize::new(0));
        let opener = make_mock_faketcp_opener(psk, Arc::clone(&faketcp_dials), false);

        let eng = TsubasaEngine::new(tokio::runtime::Handle::current());
        eng.set_faketcp_dialer(Some(FakeTcpTransport::make_dialer(opener)));
        eng.set_failover_silent_limit_for_testing(Some(Duration::from_millis(450)));
        eng.set_autowire_tick_for_testing(Some(Duration::from_millis(120)));

        let (tx, mut rx) = tokio::sync::mpsc::unbounded_channel();
        let mut cfg = base_cfg(&server, &psk, "faketcp-auto");
        cfg.fake_tcp_port = 15301;
        eng.start(
            cfg,
            Arc::new(move |pkts| {
                let _ = tx.send(pkts);
            }),
        )
        .await
        .expect("faketcp-auto starts on UDP");

        assert_eq!(eng.telemetry_snapshot().transport, "udp+bbr");
        assert_eq!(faketcp_dials.load(Ordering::SeqCst), 0);

        // Blackhole UDP and keep sending packets: faketcp-auto must switch over to Fake-TCP!
        udp_blackhole.store(true, Ordering::SeqCst);
        let probe = make_ipv4_udp_pkt(b"autowire-to-faketcp");
        let dl = Instant::now() + Duration::from_secs(4);
        while eng.telemetry_snapshot().transport != "faketcp+bbr" && Instant::now() < dl {
            eng.push_packets(std::slice::from_ref(&probe));
            tokio::time::sleep(Duration::from_millis(100)).await;
        }
        assert_eq!(
            eng.telemetry_snapshot().transport,
            "faketcp+bbr",
            "faketcp-auto must switch to Fake-TCP when UDP goes silent"
        );
        assert!(faketcp_dials.load(Ordering::SeqCst) >= 1);

        // Verify data now flows end-to-end over the Fake-TCP transport!
        let probe2 = make_ipv4_udp_pkt(b"carried-over-faketcp");
        eng.push_packets(std::slice::from_ref(&probe2));
        let mut saw_probe2 = false;
        let rx_dl = Instant::now() + Duration::from_secs(2);
        while Instant::now() < rx_dl {
            if let Ok(Some(batch)) =
                tokio::time::timeout(Duration::from_millis(200), rx.recv()).await
            {
                if batch.iter().any(|p| p == &probe2) {
                    saw_probe2 = true;
                    break;
                }
            }
        }
        assert!(saw_probe2, "data must flow cleanly after switching to Fake-TCP");

        eng.stop();
        srv_stop.notify_waiters();
    }
}
