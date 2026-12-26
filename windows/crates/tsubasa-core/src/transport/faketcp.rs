// SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0

//! Portable Fake-TCP client transport over a pluggable raw IP+TCP packet socket
//! (`WinDivertSocket` on elevated Windows service mode, or mock/loopback channels in tests).
//!
//! Matches upstream `third_party/tsubasa/internal/faketcp/dial.go`, `relay/faketcp_wire.go`,
//! `relay/look.go` (`handshakeSegments`), and Apple `FakeTCPTransport.swift`:
//! - Dual-stack IPv4 & IPv6 with `SynToken` ISN authentication (`relay/syntoken.go`)
//! - 3-way Fake-TCP SYN / SYN-ACK / ACK handshake with 300ms SYN retry and RFC 5961 RST handling
//! - Chrome 158 TLS 1.3 segment handshake (`SegClient` + `RecordShaper`) when `look` is set, OR
//!   standard X25519+PSK handshake (with optional `Obfuscator`)
//! - Post-handshake `Cap312` `.short()` upgrade + interior TLS-record PSH elision (`seal_run`)
//! - Synchronous two-step `CapPQ` ML-KEM-768 upgrade BEFORE steady-state delivery starts
//! - Clean teardown sending `RST|ACK` without firing `on_disconnect` on intentional close.

use crate::crypto::{
    TsubasaCryptoError, TsubasaInitiator, TsubasaSession, CAP_310, CAP_312, CAP_DATAGRAM, CAP_PQ,
    CAP_STREAM,
};
use crate::faketcp::{
    syn_isn, FakeTcpEndpoint, RecordShaper, SegClient, MAX_PAYLOAD,
};
use crate::link::{pq_wait, LinkEvent, TsubasaLink, PQ_TIMEOUT};
use crate::mimic::{MimicError, WireShaper};
use crate::obfs::{ObfsMode, Obfuscator, ShortObfuscator};
use crate::transport::{RingLogger, ServerEndpoint, TsubasaEngineError};
use parking_lot::{Condvar, Mutex};
use rand::Rng;
use std::collections::VecDeque;
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr, ToSocketAddrs, UdpSocket};
use std::sync::Arc;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

/// Additional wire framing bytes for IPv4+TCP (40B) vs IPv4+UDP (28B) (`relay/faketcp_wire.go`).
pub const FAKE_TCP_WIRE_OVERHEAD: usize = 12;
/// Additional wire framing bytes for IPv6 (40B) vs IPv4 (20B) (`relay/faketcp_wire.go`).
pub const IPV6_EXTRA_OVERHEAD: usize = 20;
/// Idle keepalive beat under Fake-TCP `-look` (`relay/rest.go:tcpSays`).
pub const FAKE_TCP_LOOK_KEEPALIVE: Duration = Duration::from_secs(45);

const RECV_BUF_BYTES: usize = 1 << 17; // 128 KiB, matching `raw_windows.go:batch`

/// Errors returned when opening a raw IP+TCP packet socket (`WinDivertSocket` or test mock).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RawFakeTcpOpenError {
    /// WinDivert driver is missing, unsigned/blocked, or process lacks Administrator privileges.
    DriverUnavailable(String),
    /// Requested ephemeral local TCP port is already bound.
    PortInUse(String),
    /// Other socket/driver failure.
    Failed(String),
}

impl std::fmt::Display for RawFakeTcpOpenError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::DriverUnavailable(m) | Self::PortInUse(m) | Self::Failed(m) => f.write_str(m),
        }
    }
}

/// Low-level raw IP+TCP packet socket abstraction (`WinDivertSocket` on Windows; mock in tests).
pub trait RawFakeTcpSocket: Send + Sync + 'static {
    fn send_raw(&self, pkt: &[u8]) -> Result<(), String>;
    fn recv_batch(&self, buf: &mut [u8]) -> Result<Vec<Vec<u8>>, String>;
    fn close(&self);
}

/// Factory creating a `RawFakeTcpSocket` bound to `(local_ip, local_port, remote_ip, remote_port)`.
pub type RawFakeTcpOpener = Arc<
    dyn Fn(IpAddr, u16, IpAddr, u16) -> Result<Arc<dyn RawFakeTcpSocket>, RawFakeTcpOpenError>
        + Send
        + Sync,
>;

/// Pluggable Fake-TCP datagram wire backend consumed by `TsubasaEngine`.
pub trait FakeTcpWireBackend: Send + Sync {
    fn shaper_overhead(&self) -> usize;
    fn send(&self, sealed: &[u8]) -> bool;
    fn send_batch(&self, sealed_batch: &[Vec<u8>]) -> bool;
    fn close(&self);
}

/// Failure modes from `FakeTcpDialer`: distinguishes missing/unprivileged driver (triggers graceful
/// fallback to UDP/TCP-TLS even in `faketcp` mode) from protocol/network errors.
#[derive(Debug)]
pub enum FakeTcpDialError {
    DriverUnavailable(String),
    Engine(TsubasaEngineError),
}

impl std::fmt::Display for FakeTcpDialError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::DriverUnavailable(msg) => f.write_str(msg),
            Self::Engine(e) => write!(f, "{e}"),
        }
    }
}

pub type MakeFakeTcpLinkFn = Arc<
    dyn Fn(TsubasaSession, Duration, usize, bool) -> Result<Arc<TsubasaLink>, TsubasaEngineError>
        + Send
        + Sync,
>;

pub type DatagramBatchFn = Arc<dyn Fn(Vec<Vec<u8>>) + Send + Sync>;
pub type DisconnectFn = Arc<dyn Fn(String) + Send + Sync>;
pub type FakeTcpDialResult =
    Result<(Arc<TsubasaLink>, Arc<dyn FakeTcpWireBackend>, Duration), FakeTcpDialError>;

pub struct FakeTcpDialParams {
    pub endpoint: ServerEndpoint,
    pub psk: Vec<u8>,
    pub look: String,
    pub look_name: String,
    pub obfs_enabled: bool,
    pub obfs_prefix: String,
    pub enable_pq: bool,
    pub timeout: Duration,
    pub cancel_check: Arc<dyn Fn() -> bool + Send + Sync>,
    pub logger: Arc<RingLogger>,
    pub make_link: MakeFakeTcpLinkFn,
    pub on_datagram_batch: DatagramBatchFn,
    pub on_disconnect: DisconnectFn,
}

pub type FakeTcpDialer = Arc<dyn Fn(FakeTcpDialParams) -> FakeTcpDialResult + Send + Sync>;

#[derive(Clone)]
enum ActiveFakeShaper {
    None,
    Record { shaper: Box<RecordShaper>, joined: bool },
    Obfs(Arc<Obfuscator>),
    ShortObfs { shaper: Arc<ShortObfuscator>, joined: bool },
}

impl ActiveFakeShaper {
    fn overhead(&self) -> usize {
        match self {
            Self::None => 0,
            Self::Record { shaper, .. } => shaper.overhead(),
            Self::Obfs(o) => o.overhead(),
            Self::ShortObfs { shaper, .. } => shaper.overhead(),
        }
    }

    fn joined(&self) -> bool {
        match self {
            Self::None | Self::Obfs(_) => false,
            Self::Record { joined, .. } | Self::ShortObfs { joined, .. } => *joined,
        }
    }

    fn wrap(&self, sealed: &[u8]) -> Vec<u8> {
        match self {
            Self::None => sealed.to_vec(),
            Self::Record { shaper, .. } => shaper.wrap(sealed),
            Self::Obfs(o) => o.wrap(sealed),
            Self::ShortObfs { shaper, .. } => shaper.wrap(sealed),
        }
    }

    fn unwrap(&self, raw: &[u8]) -> Option<Vec<u8>> {
        match self {
            Self::None => Some(raw.to_vec()),
            Self::Record { shaper, .. } => shaper.unwrap(raw).ok(),
            Self::Obfs(o) => o.unwrap(raw).ok(),
            Self::ShortObfs { shaper, .. } => shaper.unwrap(raw).ok(),
        }
    }

    fn upgrade_for_cap312(&mut self) {
        match self {
            Self::Record { shaper, joined } => {
                **shaper = shaper.short();
                *joined = true;
            }
            Self::Obfs(o) if o.mode().supports_cap312() => {
                let is_tls = o.mode() == ObfsMode::Tls;
                *self = Self::ShortObfs {
                    shaper: Arc::new(o.short()),
                    joined: is_tls,
                };
            }
            Self::None | Self::Obfs(_) | Self::ShortObfs { .. } => {}
        }
    }
}

struct DeliveryState {
    closed: bool,
    disconnect_fired: bool,
    handshake_mode: bool,
    handshake_inbox: VecDeque<Vec<u8>>,
    on_datagram_batch: Option<DatagramBatchFn>,
    on_disconnect: Option<DisconnectFn>,
}

/// Complete client-side Fake-TCP wire backend over a `RawFakeTcpSocket`.
pub struct FakeTcpTransport {
    raw: Arc<dyn RawFakeTcpSocket>,
    endpoint: FakeTcpEndpoint,
    local_port: u16,
    remote_addr: SocketAddr,
    shaper: Mutex<ActiveFakeShaper>,
    delivery: Mutex<DeliveryState>,
    hs_cvar: Condvar,
    logger: Arc<RingLogger>,
}

impl FakeTcpTransport {
    /// Creates a `FakeTcpDialer` backed by `opener` (e.g. `WinDivertSocket::open` on Windows
    /// or an in-memory/loopback socket pair in cross-platform tests).
    pub fn make_dialer(opener: RawFakeTcpOpener) -> FakeTcpDialer {
        Arc::new(move |params| Self::dial_and_handshake(params, &opener))
    }

    fn resolve_endpoint(ep: &ServerEndpoint) -> Result<SocketAddr, TsubasaEngineError> {
        if let Ok(ip) = ep.host.parse::<IpAddr>() {
            return Ok(SocketAddr::new(ip, ep.port));
        }
        let addrs = (ep.host.as_str(), ep.port)
            .to_socket_addrs()
            .map_err(|e| TsubasaEngineError::DnsFailed(format!("{}:{}: {e}", ep.host, ep.port)))?;
        let mut fallback = None;
        for a in addrs {
            if a.is_ipv4() {
                return Ok(a);
            }
            if fallback.is_none() {
                fallback = Some(a);
            }
        }
        fallback.ok_or_else(|| {
            TsubasaEngineError::DnsFailed(format!("{}:{} 无解析结果", ep.host, ep.port))
        })
    }

    fn discover_local_ip(remote: SocketAddr) -> Result<IpAddr, TsubasaEngineError> {
        if remote.ip().is_loopback() {
            return Ok(remote.ip());
        }
        let bind_addr = match remote {
            SocketAddr::V4(_) => SocketAddr::new(IpAddr::V4(Ipv4Addr::UNSPECIFIED), 0),
            SocketAddr::V6(_) => SocketAddr::new(IpAddr::V6(Ipv6Addr::UNSPECIFIED), 0),
        };
        let probe = UdpSocket::bind(bind_addr).map_err(|e| {
            TsubasaEngineError::SocketFailed(format!("faketcp local route probe bind: {e}"))
        })?;
        probe.connect(remote).map_err(|e| {
            TsubasaEngineError::SocketFailed(format!("faketcp route to {remote}: {e}"))
        })?;
        let local = probe.local_addr().map_err(|e| {
            TsubasaEngineError::SocketFailed(format!("faketcp local addr: {e}"))
        })?;
        Ok(local.ip())
    }

    pub fn dial_and_handshake(
        params: FakeTcpDialParams,
        opener: &RawFakeTcpOpener,
    ) -> FakeTcpDialResult {
        let remote_addr = Self::resolve_endpoint(&params.endpoint).map_err(FakeTcpDialError::Engine)?;
        let local_ip = Self::discover_local_ip(remote_addr).map_err(FakeTcpDialError::Engine)?;
        if local_ip.is_ipv4() != remote_addr.is_ipv4() {
            return Err(FakeTcpDialError::Engine(TsubasaEngineError::SocketFailed(
                format!("faketcp address family mismatch: {local_ip} -> {remote_addr}"),
            )));
        }

        // Choose an ephemeral local TCP port in Windows dynamic range [49152, 65535] (matching `dial.go:46`).
        let mut opened: Option<(u16, Arc<dyn RawFakeTcpSocket>)> = None;
        for _ in 0..16 {
            let port: u16 = 49152 + rand::thread_rng().gen_range(0..16384u16);
            match opener(local_ip, port, remote_addr.ip(), remote_addr.port()) {
                Ok(sock) => {
                    opened = Some((port, sock));
                    break;
                }
                Err(RawFakeTcpOpenError::PortInUse(_)) => continue,
                Err(RawFakeTcpOpenError::DriverUnavailable(reason)) => {
                    return Err(FakeTcpDialError::DriverUnavailable(reason));
                }
                Err(RawFakeTcpOpenError::Failed(reason)) => {
                    return Err(FakeTcpDialError::Engine(TsubasaEngineError::SocketFailed(
                        reason,
                    )));
                }
            }
        }
        let Some((local_port, raw_sock)) = opened else {
            return Err(FakeTcpDialError::Engine(TsubasaEngineError::SocketFailed(
                "faketcp: unable to allocate free ephemeral port after 16 attempts".into(),
            )));
        };

        let look_trimmed = params.look.trim().to_ascii_lowercase();
        let use_seg_look = !look_trimmed.is_empty();
        let effective_look_name = if params.look_name.trim().is_empty() {
            params.endpoint.host.trim().to_string()
        } else {
            params.look_name.trim().to_string()
        };

        let now_unix = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_or(0, |d| d.as_secs() as i64);
        let isn = syn_isn(&params.psk, now_unix, use_seg_look);

        let initial_shaper = if use_seg_look {
            ActiveFakeShaper::Record {
                shaper: Box::new(RecordShaper::new(&params.psk)),
                joined: false,
            }
        } else if params.obfs_enabled {
            ActiveFakeShaper::Obfs(Arc::new(Obfuscator::new(
                &params.psk,
                ObfsMode::from_wire_name(&params.obfs_prefix),
            )))
        } else {
            ActiveFakeShaper::None
        };

        let endpoint = FakeTcpEndpoint::new(
            local_ip,
            local_port,
            remote_addr.ip(),
            remote_addr.port(),
            isn,
            false,
        );

        let transport = Arc::new(Self {
            raw: raw_sock,
            endpoint,
            local_port,
            remote_addr,
            shaper: Mutex::new(initial_shaper.clone()),
            delivery: Mutex::new(DeliveryState {
                closed: false,
                disconnect_fired: false,
                handshake_mode: true,
                handshake_inbox: VecDeque::new(),
                on_datagram_batch: Some(params.on_datagram_batch),
                on_disconnect: Some(params.on_disconnect),
            }),
            hs_cvar: Condvar::new(),
            logger: Arc::clone(&params.logger),
        });

        transport.spawn_reader();

        let outcome = transport.complete_handshake(
            &params.psk,
            use_seg_look,
            &effective_look_name,
            params.enable_pq,
            &initial_shaper,
            params.timeout.max(Duration::from_secs(1)),
            &params.cancel_check,
            &params.make_link,
        );

        match outcome {
            Ok((link, hs_rtt)) => Ok((link, transport, hs_rtt)),
            Err(e) => {
                transport.close();
                Err(FakeTcpDialError::Engine(e))
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn complete_handshake(
        &self,
        psk: &[u8],
        use_seg_look: bool,
        look_name: &str,
        enable_pq: bool,
        initial_shaper: &ActiveFakeShaper,
        timeout: Duration,
        cancel_check: &Arc<dyn Fn() -> bool + Send + Sync>,
        make_link: &MakeFakeTcpLinkFn,
    ) -> Result<(Arc<TsubasaLink>, Duration), TsubasaEngineError> {
        let deadline = Instant::now() + timeout;

        // 1. 3-way Fake-TCP handshake (SYN every 300ms until SYN+ACK -> ACK).
        while Instant::now() < deadline && !cancel_check() && !self.endpoint.is_closed() {
            if let Some(syn) = self.endpoint.open() {
                if let Err(e) = self.raw.send_raw(&syn) {
                    return Err(TsubasaEngineError::SocketFailed(format!(
                        "faketcp SYN send: {e}"
                    )));
                }
            }
            let step_end = (Instant::now() + Duration::from_millis(300)).min(deadline);
            let mut st = self.delivery.lock();
            while Instant::now() < step_end
                && !st.closed
                && !self.endpoint.established()
                && !self.endpoint.is_closed()
                && !cancel_check()
            {
                let rem = step_end
                    .saturating_duration_since(Instant::now())
                    .min(Duration::from_millis(50));
                if rem.is_zero() {
                    break;
                }
                self.hs_cvar.wait_for(&mut st, rem);
            }
            if self.endpoint.established() || self.endpoint.is_closed() || st.closed {
                break;
            }
        }
        if cancel_check() {
            return Err(TsubasaEngineError::Cancelled);
        }
        if self.endpoint.is_closed() {
            return Err(TsubasaEngineError::HandshakeFailed(
                "Fake-TCP reset (RST) during TCP handshake".into(),
            ));
        }
        if !self.endpoint.established() {
            return Err(TsubasaEngineError::HandshakeTimeout);
        }

        // 2. Tsubasa Wire v2 session handshake over established Fake-TCP wire.
        let (session, hs_rtt) = if use_seg_look {
            self.perform_tls_segments_handshake(psk, look_name, deadline, cancel_check)?
        } else {
            self.perform_standard_handshake(psk, enable_pq, initial_shaper, deadline, cancel_check)?
        };

        // 3. Upgrade active shaper to Cap312 short mode (+ PSH elision) if negotiated.
        if session.has_capability(CAP_312) {
            self.shaper.lock().upgrade_for_cap312();
        }
        let active_shaper = self.shaper.lock().clone();
        let link = make_link(
            session,
            hs_rtt,
            active_shaper.overhead(),
            self.remote_addr.is_ipv6(),
        )?;

        // 4. Synchronous two-step CapPQ upgrade BEFORE steady-state delivery starts.
        if link.pq_pending() {
            self.perform_pq_upgrade(&link, &active_shaper, hs_rtt, cancel_check)?;
        }

        // 5. Switch reader thread from handshake inbox to steady-state batch delivery.
        if !self.activate_steady_state_delivery() {
            return Err(TsubasaEngineError::HandshakeFailed(
                "Fake-TCP reset (RST) before steady state".into(),
            ));
        }

        Ok((link, hs_rtt))
    }

    fn send_plain_segment(&self, payload: &[u8]) -> bool {
        if payload.len() > MAX_PAYLOAD {
            return false;
        }
        let Some(pkt) = self.endpoint.seal(payload) else {
            return false;
        };
        self.raw.send_raw(&pkt).is_ok()
    }

    fn wait_handshake_segment(
        &self,
        until: Instant,
        cancel_check: &Arc<dyn Fn() -> bool + Send + Sync>,
    ) -> Option<Vec<u8>> {
        let mut st = self.delivery.lock();
        loop {
            if let Some(seg) = st.handshake_inbox.pop_front() {
                return Some(seg);
            }
            if st.closed || self.endpoint.is_closed() || cancel_check() {
                return None;
            }
            let now = Instant::now();
            if now >= until {
                return None;
            }
            let wait = until
                .saturating_duration_since(now)
                .min(Duration::from_millis(50));
            self.hs_cvar.wait_for(&mut st, wait);
        }
    }

    fn perform_tls_segments_handshake(
        &self,
        psk: &[u8],
        server_name: &str,
        deadline: Instant,
        cancel_check: &Arc<dyn Fn() -> bool + Send + Sync>,
    ) -> Result<(TsubasaSession, Duration), TsubasaEngineError> {
        let caps = CAP_PQ | CAP_STREAM | CAP_DATAGRAM | CAP_310 | CAP_312;
        let (mut cli, hello_segs) = SegClient::start_tls_segments(psk, server_name, caps)
            .map_err(|e| TsubasaEngineError::HandshakeFailed(e.to_string()))?;

        let t0 = Instant::now();
        for seg in &hello_segs {
            let _ = self.send_plain_segment(seg);
        }
        let mut wait_ms = 300u64;
        let mut next_resend = t0 + Duration::from_millis(wait_ms);

        while Instant::now() < deadline && !cancel_check() && !self.endpoint.is_closed() {
            let step_limit = deadline.min(next_resend);
            if let Some(seg) = self.wait_handshake_segment(step_limit, cancel_check) {
                match cli.receive(&seg) {
                    Ok(Some(sess)) => {
                        let rtt = t0.elapsed().max(Duration::from_millis(1));
                        let _ = self.send_plain_segment(&cli.finished());
                        return Ok((sess, rtt));
                    }
                    Ok(None) => {}
                    Err(MimicError::Crypto(TsubasaCryptoError::UnsupportedVersion {
                        peer_min,
                        peer_max,
                    })) => {
                        return Err(TsubasaEngineError::UnsupportedVersion { peer_min, peer_max });
                    }
                    Err(e) => {
                        return Err(TsubasaEngineError::HandshakeFailed(e.to_string()));
                    }
                }
            } else if cancel_check() {
                return Err(TsubasaEngineError::Cancelled);
            } else if self.endpoint.is_closed() {
                return Err(TsubasaEngineError::HandshakeFailed(
                    "Fake-TCP reset (RST) during TLS segment handshake".into(),
                ));
            } else if Instant::now() >= next_resend && Instant::now() < deadline {
                for seg in cli.hello() {
                    let _ = self.send_plain_segment(&seg);
                }
                wait_ms = (wait_ms * 2).min(2400);
                next_resend = Instant::now() + Duration::from_millis(wait_ms);
            }
        }
        if cancel_check() {
            return Err(TsubasaEngineError::Cancelled);
        }
        if self.endpoint.is_closed() {
            return Err(TsubasaEngineError::HandshakeFailed(
                "Fake-TCP reset (RST) during TLS segment handshake".into(),
            ));
        }
        Err(TsubasaEngineError::HandshakeTimeout)
    }

    fn perform_standard_handshake(
        &self,
        psk: &[u8],
        enable_pq: bool,
        shaper: &ActiveFakeShaper,
        deadline: Instant,
        cancel_check: &Arc<dyn Fn() -> bool + Send + Sync>,
    ) -> Result<(TsubasaSession, Duration), TsubasaEngineError> {
        let can_cap312 = match shaper {
            ActiveFakeShaper::Obfs(o) => o.mode().supports_cap312(),
            _ => true,
        };
        let caps = (if enable_pq { CAP_PQ } else { 0 })
            | CAP_STREAM
            | CAP_DATAGRAM
            | CAP_310
            | (if can_cap312 { CAP_312 } else { 0 });
        let initiator = TsubasaInitiator::new(psk, caps)
            .map_err(|e| TsubasaEngineError::HandshakeFailed(e.to_string()))?;
        let hello = initiator
            .make_hello()
            .map_err(|e| TsubasaEngineError::HandshakeFailed(e.to_string()))?;
        let wire_hello = shaper.wrap(&hello);

        let t0 = Instant::now();
        let _ = self.send_plain_segment(&wire_hello);
        let mut next_resend = t0 + Duration::from_millis(400);

        while Instant::now() < deadline && !cancel_check() && !self.endpoint.is_closed() {
            let step_limit = deadline.min(next_resend);
            if let Some(raw_seg) = self.wait_handshake_segment(step_limit, cancel_check) {
                let Some(inner) = shaper.unwrap(&raw_seg) else {
                    continue;
                };
                match initiator.finish(&inner) {
                    Ok(sess) => {
                        let rtt = t0.elapsed().max(Duration::from_millis(1));
                        return Ok((sess, rtt));
                    }
                    Err(TsubasaCryptoError::UnsupportedVersion { peer_min, peer_max }) => {
                        return Err(TsubasaEngineError::UnsupportedVersion { peer_min, peer_max });
                    }
                    Err(_) => continue,
                }
            } else if cancel_check() {
                return Err(TsubasaEngineError::Cancelled);
            } else if self.endpoint.is_closed() {
                return Err(TsubasaEngineError::HandshakeFailed(
                    "Fake-TCP reset (RST) during handshake".into(),
                ));
            } else if Instant::now() >= next_resend && Instant::now() < deadline {
                let _ = self.send_plain_segment(&wire_hello);
                next_resend = Instant::now() + Duration::from_millis(400);
            }
        }
        if cancel_check() {
            return Err(TsubasaEngineError::Cancelled);
        }
        if self.endpoint.is_closed() {
            return Err(TsubasaEngineError::HandshakeFailed(
                "Fake-TCP reset (RST) during handshake".into(),
            ));
        }
        Err(TsubasaEngineError::HandshakeTimeout)
    }

    fn perform_pq_upgrade(
        &self,
        link: &TsubasaLink,
        shaper: &ActiveFakeShaper,
        hs_rtt: Duration,
        cancel_check: &Arc<dyn Fn() -> bool + Send + Sync>,
    ) -> Result<(), TsubasaEngineError> {
        let first = link
            .pq_initiate()
            .map_err(TsubasaEngineError::HandshakeFailed)?;
        if !link.pq_pending() {
            return Ok(());
        }
        for w in first {
            let _ = self.send_plain_segment(&shaper.wrap(&w));
        }

        let wait = pq_wait(hs_rtt);
        let end = Instant::now() + PQ_TIMEOUT;
        let mut next = Instant::now() + wait;

        while link.pq_pending() {
            if cancel_check() {
                return Err(TsubasaEngineError::Cancelled);
            }
            if self.endpoint.is_closed() {
                return Err(TsubasaEngineError::HandshakeFailed(
                    "Fake-TCP reset (RST) during post-quantum upgrade".into(),
                ));
            }
            if let Some(err) = link.pq_err() {
                return Err(TsubasaEngineError::HandshakeFailed(format!(
                    "post-quantum exchange: {err}"
                )));
            }
            let now = Instant::now();
            if now >= end {
                return Err(TsubasaEngineError::HandshakeFailed(
                    "post-quantum exchange: no answer in time".into(),
                ));
            }
            if now >= next {
                for w in link.pq_tick() {
                    let _ = self.send_plain_segment(&shaper.wrap(&w));
                }
                next = now + wait;
            }
            let step_limit = next.min(end);
            if let Some(raw_seg) = self.wait_handshake_segment(step_limit, cancel_check) {
                let Some(inner) = shaper.unwrap(&raw_seg) else {
                    continue;
                };
                if let Ok(evs) = link.decode(&inner) {
                    for ev in evs {
                        if let LinkEvent::Reply { datagrams } = ev {
                            for w in datagrams {
                                let _ = self.send_plain_segment(&shaper.wrap(&w));
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn activate_steady_state_delivery(&self) -> bool {
        let (ok, pending, cb) = {
            let mut st = self.delivery.lock();
            if st.closed || self.endpoint.is_closed() {
                return false;
            }
            st.handshake_mode = false;
            let leftovers: Vec<Vec<u8>> = st.handshake_inbox.drain(..).collect();
            (true, leftovers, st.on_datagram_batch.clone())
        };
        if !ok {
            return false;
        }
        if !pending.is_empty() {
            if let Some(cb) = cb {
                let shaper = self.shaper.lock().clone();
                let mut unwrapped = Vec::with_capacity(pending.len());
                for seg in pending {
                    if let Some(inner) = shaper.unwrap(&seg) {
                        unwrapped.push(inner);
                    }
                }
                if !unwrapped.is_empty() {
                    cb(unwrapped);
                }
            }
        }
        true
    }

    fn handle_peer_reset(&self, reason: String) {
        enum Action {
            Ignore,
            AbortHandshake,
            Disconnect(Option<DisconnectFn>),
        }
        let act = {
            let mut st = self.delivery.lock();
            if st.closed || st.disconnect_fired {
                Action::Ignore
            } else if st.handshake_mode {
                st.disconnect_fired = true;
                Action::AbortHandshake
            } else {
                st.closed = true;
                st.disconnect_fired = true;
                st.handshake_inbox.clear();
                st.on_datagram_batch = None;
                Action::Disconnect(st.on_disconnect.take())
            }
        };

        match act {
            Action::Ignore => {}
            Action::AbortHandshake => {
                self.logger.log(format!(
                    "Fake-TCP peer/path reset during handshake localPort={} -> {} ({reason})",
                    self.local_port, self.remote_addr
                ));
                self.hs_cvar.notify_all();
            }
            Action::Disconnect(cb) => {
                self.logger.log(format!(
                    "Fake-TCP peer/path reset localPort={} -> {} ({reason})",
                    self.local_port, self.remote_addr
                ));
                self.raw.close();
                self.hs_cvar.notify_all();
                if let Some(cb) = cb {
                    cb(reason);
                }
            }
        }
    }

    fn spawn_reader(self: &Arc<Self>) {
        let me = Arc::clone(self);
        let _ = std::thread::Builder::new()
            .name("tsubasa-faketcp-rx".into())
            .spawn(move || me.run_read_loop());
    }

    fn run_read_loop(self: Arc<Self>) {
        let mut buf = vec![0u8; RECV_BUF_BYTES];
        loop {
            if self.delivery.lock().closed {
                break;
            }
            let pkts = match self.raw.recv_batch(&mut buf) {
                Ok(batch) => batch,
                Err(e) => {
                    if !self.delivery.lock().closed {
                        self.handle_peer_reset(format!("Fake-TCP raw recv closed: {e}"));
                    }
                    break;
                }
            };

            let mut steady_batch: Vec<Vec<u8>> = Vec::new();
            let mut notify_hs = false;
            let mut peer_reset = false;

            for raw_pkt in pkts {
                let was_est = self.endpoint.established();
                let (replies, payloads) = self.endpoint.on_packet(&raw_pkt);
                for rep in replies {
                    let _ = self.raw.send_raw(&rep);
                }
                if !was_est && self.endpoint.established() {
                    notify_hs = true;
                }
                if self.endpoint.is_closed() {
                    peer_reset = true;
                    break;
                }
                if payloads.is_empty() {
                    continue;
                }
                let mut st = self.delivery.lock();
                if st.closed {
                    break;
                }
                if st.handshake_mode {
                    for p in payloads {
                        st.handshake_inbox.push_back(p);
                    }
                    notify_hs = true;
                } else {
                    drop(st);
                    let shaper = self.shaper.lock().clone();
                    for p in payloads {
                        if let Some(inner) = shaper.unwrap(&p) {
                            steady_batch.push(inner);
                        }
                    }
                }
            }

            if notify_hs {
                self.hs_cvar.notify_all();
            }
            if !steady_batch.is_empty() {
                let cb = self.delivery.lock().on_datagram_batch.clone();
                if let Some(cb) = cb {
                    cb(steady_batch);
                }
            }
            if peer_reset {
                self.handle_peer_reset("Fake-TCP reset (RST)".into());
                break;
            }
        }
    }
}

impl FakeTcpWireBackend for FakeTcpTransport {
    fn shaper_overhead(&self) -> usize {
        self.shaper.lock().overhead()
    }

    fn send(&self, sealed: &[u8]) -> bool {
        if self.delivery.lock().closed {
            return false;
        }
        let wire = self.shaper.lock().wrap(sealed);
        if wire.len() > MAX_PAYLOAD {
            return false;
        }
        let Some(pkt) = self.endpoint.seal(&wire) else {
            if self.endpoint.is_closed() {
                self.handle_peer_reset("Fake-TCP reset (RST)".into());
            }
            return false;
        };
        self.raw.send_raw(&pkt).is_ok()
    }

    fn send_batch(&self, sealed_batch: &[Vec<u8>]) -> bool {
        if self.delivery.lock().closed {
            return false;
        }
        if sealed_batch.is_empty() {
            return true;
        }
        let shaper = self.shaper.lock().clone();
        let mut wires = Vec::with_capacity(sealed_batch.len());
        for s in sealed_batch {
            let w = shaper.wrap(s);
            if w.len() <= MAX_PAYLOAD {
                wires.push(w);
            }
        }
        if wires.is_empty() {
            return true;
        }
        let slices: Vec<&[u8]> = wires.iter().map(Vec::as_slice).collect();
        let Some(pkts) = self.endpoint.seal_run(&slices, shaper.joined()) else {
            if self.endpoint.is_closed() {
                self.handle_peer_reset("Fake-TCP reset (RST)".into());
            }
            return false;
        };
        let mut ok = true;
        for pkt in pkts {
            if self.raw.send_raw(&pkt).is_err() {
                ok = false;
                if self.delivery.lock().closed {
                    break;
                }
            }
        }
        ok
    }

    fn close(&self) {
        let should_close = {
            let mut st = self.delivery.lock();
            if st.closed {
                false
            } else {
                st.closed = true;
                st.disconnect_fired = true; // Intentional close MUST NEVER fire on_disconnect
                st.on_datagram_batch = None;
                st.on_disconnect = None;
                st.handshake_inbox.clear();
                true
            }
        };
        if !should_close {
            return;
        }
        if let Some(rst) = self.endpoint.reset() {
            let _ = self.raw.send_raw(&rst);
        }
        self.raw.close();
        self.hs_cvar.notify_all();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::crypto::{TsubasaResponder, CAPABILITIES};
    use crate::faketcp::{parse_packet, SynGate, FLAG_ACK, FLAG_PSH, FLAG_RST, FLAG_SYN};
    use crate::wire::{DropWindow, SizingPolicy};
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use std::sync::mpsc;

    /// In-memory bidirectional raw packet pipe simulating a WinDivert-diverted TCP link.
    struct MockRawSocket {
        tx: Mutex<Option<mpsc::Sender<Vec<u8>>>>,
        rx: Mutex<mpsc::Receiver<Vec<u8>>>,
        closed: AtomicBool,
    }

    impl MockRawSocket {
        fn pair() -> (Arc<Self>, mpsc::Sender<Vec<u8>>, mpsc::Receiver<Vec<u8>>) {
            let (c2s_tx, c2s_rx) = mpsc::channel();
            let (s2c_tx, s2c_rx) = mpsc::channel();
            let sock = Arc::new(Self {
                tx: Mutex::new(Some(c2s_tx)),
                rx: Mutex::new(s2c_rx),
                closed: AtomicBool::new(false),
            });
            (sock, s2c_tx, c2s_rx)
        }
    }

    impl RawFakeTcpSocket for MockRawSocket {
        fn send_raw(&self, pkt: &[u8]) -> Result<(), String> {
            if self.closed.load(Ordering::Acquire) {
                return Err("mock socket closed".into());
            }
            let guard = self.tx.lock();
            let Some(ref tx) = *guard else {
                return Err("mock socket closed".into());
            };
            tx.send(pkt.to_vec()).map_err(|e| e.to_string())
        }

        fn recv_batch(&self, _buf: &mut [u8]) -> Result<Vec<Vec<u8>>, String> {
            let rx = self.rx.lock();
            loop {
                if self.closed.load(Ordering::Acquire) {
                    return Err("mock socket closed".into());
                }
                match rx.recv_timeout(Duration::from_millis(20)) {
                    Ok(first) => {
                        let mut batch = vec![first];
                        while let Ok(more) = rx.try_recv() {
                            batch.push(more);
                        }
                        return Ok(batch);
                    }
                    Err(mpsc::RecvTimeoutError::Timeout) => continue,
                    Err(mpsc::RecvTimeoutError::Disconnected) => {
                        return Err("mock peer disconnected".into());
                    }
                }
            }
        }

        fn close(&self) {
            self.closed.store(true, Ordering::Release);
            *self.tx.lock() = None;
        }
    }

    fn make_test_ipv4_pkt(payload: &[u8]) -> Vec<u8> {
        let total = 20 + payload.len();
        let mut p = vec![0u8; total];
        p[0] = 0x45;
        p[2..4].copy_from_slice(&(total as u16).to_be_bytes());
        p[9] = 17; // UDP
        p[12..16].copy_from_slice(&[10, 9, 0, 42]);
        p[16..20].copy_from_slice(&[1, 1, 1, 1]);
        p[20..].copy_from_slice(payload);
        p
    }

    /// Runs a mock Fake-TCP server thread supporting SynGate, standard X25519+CapPQ+Cap312,
    /// obfs=tls PSH-elision verification, echo data, and optional scripted exact-seq RST injection.
    fn spawn_mock_faketcp_server(
        psk: [u8; 32],
        obfs_tls: bool,
        rst_after_data: bool,
        seen_psh_elided: Arc<AtomicUsize>,
        seen_rst_from_client: Arc<AtomicBool>,
    ) -> RawFakeTcpOpener {
        Arc::new(move |local_ip, local_port, remote_ip, remote_port| {
            let (sock, s2c_tx, c2s_rx) = MockRawSocket::pair();
            let psk_c = psk;
            let psh_elided_c = Arc::clone(&seen_psh_elided);
            let rst_seen_c = Arc::clone(&seen_rst_from_client);

            std::thread::spawn(move || {
                let gate = SynGate::new(&[&psk_c]);
                let srv_ep = FakeTcpEndpoint::new(
                    remote_ip,
                    remote_port,
                    local_ip,
                    local_port,
                    0x5152_5354,
                    true,
                );
                let resp = TsubasaResponder::new(&psk_c, CAPABILITIES).unwrap();
                let mut srv_link: Option<TsubasaLink> = None;
                let mut shaper = if obfs_tls {
                    ActiveFakeShaper::Obfs(Arc::new(Obfuscator::new(&psk_c, ObfsMode::Tls)))
                } else {
                    ActiveFakeShaper::None
                };
                let mut syn_verified = false;
                let mut data_seen = 0usize;

                while let Ok(raw) = c2s_rx.recv() {
                    if let Ok(seg) = parse_packet(&raw) {
                        if (seg.flags & FLAG_RST) != 0 {
                            rst_seen_c.store(true, Ordering::SeqCst);
                            break;
                        }
                        if (seg.flags & FLAG_SYN) != 0 && !syn_verified {
                            let now_u = SystemTime::now()
                                .duration_since(UNIX_EPOCH)
                                .unwrap()
                                .as_secs() as i64;
                            assert!(
                                gate.admit(seg.seq, SocketAddr::new(local_ip, local_port), now_u),
                                "client Fake-TCP SYN ISN must pass SynGate verification"
                            );
                            syn_verified = true;
                        }
                        if srv_link.is_some()
                            && !seg.payload.is_empty()
                            && (seg.flags & FLAG_PSH) == 0
                            && (seg.flags & FLAG_ACK) != 0
                        {
                            psh_elided_c.fetch_add(1, Ordering::SeqCst);
                        }
                    }

                    let (replies, payloads) = srv_ep.on_packet(&raw);
                    for r in replies {
                        if s2c_tx.send(r).is_err() {
                            return;
                        }
                    }
                    for p in payloads {
                        let Some(inner) = shaper.unwrap(&p) else {
                            continue;
                        };
                        if srv_link.is_none() {
                            if let Ok((hs_resp, sess)) = resp.accept(&inner) {
                                let out_wire = shaper.wrap(&hs_resp);
                                if let Some(pkt) = srv_ep.seal(&out_wire) {
                                    let _ = s2c_tx.send(pkt);
                                }
                                let is_312 = sess.has_capability(CAP_312);
                                if is_312 {
                                    shaper.upgrade_for_cap312();
                                }
                                let l = TsubasaLink::new(
                                    sess,
                                    DropWindow::default(),
                                    1348,
                                    SizingPolicy::Auto,
                                )
                                .unwrap();
                                srv_link = Some(l);
                            }
                            continue;
                        }
                        let link = srv_link.as_mut().unwrap();
                        if let Ok(evs) = link.decode(&inner) {
                            for ev in evs {
                                match ev {
                                    LinkEvent::Reply { datagrams } => {
                                        for w in datagrams {
                                            let wire = shaper.wrap(&w);
                                            if let Some(pkt) = srv_ep.seal(&wire) {
                                                let _ = s2c_tx.send(pkt);
                                            }
                                        }
                                    }
                                    LinkEvent::Data { payload, .. } => {
                                        data_seen += 1;
                                        if let Ok(echoes) = link.encode(&payload) {
                                            for w in echoes {
                                                let wire = shaper.wrap(&w);
                                                if let Some(pkt) = srv_ep.seal(&wire) {
                                                    let _ = s2c_tx.send(pkt);
                                                }
                                            }
                                        }
                                        if rst_after_data && data_seen >= 1 {
                                            if let Some(rst) = srv_ep.reset() {
                                                let _ = s2c_tx.send(rst);
                                            }
                                            return;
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
    fn faketcp_transport_ipv4_pq_cap312_psh_elision_echo_and_clean_close() {
        let psk = [0x42u8; 32];
        let psh_elided = Arc::new(AtomicUsize::new(0));
        let client_rst = Arc::new(AtomicBool::new(false));
        let opener = spawn_mock_faketcp_server(
            psk,
            true,
            false,
            Arc::clone(&psh_elided),
            Arc::clone(&client_rst),
        );
        let dialer = FakeTcpTransport::make_dialer(opener);

        let (rx_tx, rx_rx) = mpsc::channel::<Vec<Vec<u8>>>();
        let disc_fired = Arc::new(AtomicBool::new(false));
        let disc_c = Arc::clone(&disc_fired);
        let logger = Arc::new(RingLogger::new(64));

        let (link, wire, rtt) = dialer(FakeTcpDialParams {
            endpoint: ServerEndpoint::parse("127.0.0.1:15301").unwrap(),
            psk: psk.to_vec(),
            look: String::new(),
            look_name: String::new(),
            obfs_enabled: true,
            obfs_prefix: "tls".into(),
            enable_pq: true,
            timeout: Duration::from_secs(5),
            cancel_check: Arc::new(|| false),
            logger,
            make_link: Arc::new(|sess, hs_rtt, obfs_ovh, is_v6| {
                let mw = 1360 - FAKE_TCP_WIRE_OVERHEAD - if is_v6 { IPV6_EXTRA_OVERHEAD } else { 0 };
                let l = TsubasaLink::new(sess, DropWindow::default(), mw, SizingPolicy::Auto)
                    .map_err(|e| TsubasaEngineError::InvalidConfig(e.to_string()))?;
                l.set_handshake_rtt(hs_rtt);
                if obfs_ovh > 0 {
                    l.enable_obfs(obfs_ovh);
                }
                Ok(Arc::new(l))
            }),
            on_datagram_batch: Arc::new(move |batch| {
                let _ = rx_tx.send(batch);
            }),
            on_disconnect: Arc::new(move |_| {
                disc_c.store(true, Ordering::SeqCst);
            }),
        })
        .expect("Fake-TCP dial + CapPQ + Cap312 handshake");

        assert!(link.secured(), "ML-KEM-768 CapPQ must complete synchronously");
        assert!(link.has_capability(CAP_312), "obfs=tls must negotiate Cap312");
        assert_eq!(wire.shaper_overhead(), 5, "Cap312 ShortObfs TLS overhead is 5B");
        assert!(rtt >= Duration::from_millis(1));

        // Send a 3-packet batch so Cap312 PSH-elision triggers on packets 0 and 1!
        let p1 = make_test_ipv4_pkt(b"faketcp-batch-1");
        let p2 = make_test_ipv4_pkt(b"faketcp-batch-2");
        let p3 = make_test_ipv4_pkt(b"faketcp-batch-3");
        let mut sealed_batch = Vec::new();
        for p in [&p1, &p2, &p3] {
            sealed_batch.extend(link.encode(p).unwrap());
        }
        assert!(wire.send_batch(&sealed_batch));

        let mut echoed = Vec::new();
        let dl = Instant::now() + Duration::from_secs(3);
        while echoed.len() < 3 && Instant::now() < dl {
            if let Ok(batch) = rx_rx.recv_timeout(Duration::from_millis(200)) {
                for raw in batch {
                    for ev in link.decode(&raw).unwrap() {
                        if let LinkEvent::Data { payload, .. } = ev {
                            echoed.push(payload);
                        }
                    }
                }
            }
        }
        assert_eq!(echoed, vec![p1, p2, p3]);
        assert!(
            psh_elided.load(Ordering::SeqCst) >= 2,
            "interior TLS records in send_batch must elide PSH flag under Cap312"
        );

        // Intentional close sends RST|ACK to peer and MUST NOT invoke on_disconnect.
        wire.close();
        std::thread::sleep(Duration::from_millis(50));
        assert!(client_rst.load(Ordering::SeqCst));
        assert!(!disc_fired.load(Ordering::SeqCst));
    }

    #[test]
    fn faketcp_transport_ipv6_and_peer_rst_fires_disconnect() {
        let psk = [0x99u8; 32];
        let opener = spawn_mock_faketcp_server(
            psk,
            false,
            true, // server injects exact-seq RST after echoing first data packet
            Arc::new(AtomicUsize::new(0)),
            Arc::new(AtomicBool::new(false)),
        );
        let dialer = FakeTcpTransport::make_dialer(opener);

        let (disc_tx, disc_rx) = mpsc::channel::<String>();
        let (rx_tx, rx_rx) = mpsc::channel::<Vec<Vec<u8>>>();

        let (link, wire, _) = dialer(FakeTcpDialParams {
            endpoint: ServerEndpoint::parse("[::1]:15301").unwrap(),
            psk: psk.to_vec(),
            look: String::new(),
            look_name: String::new(),
            obfs_enabled: false,
            obfs_prefix: "none".into(),
            enable_pq: false,
            timeout: Duration::from_secs(5),
            cancel_check: Arc::new(|| false),
            logger: Arc::new(RingLogger::new(32)),
            make_link: Arc::new(|sess, _, _, is_v6| {
                assert!(is_v6, "IPv6 endpoint must set is_v6=true");
                Ok(Arc::new(
                    TsubasaLink::new(sess, DropWindow::default(), 1328, SizingPolicy::Auto).unwrap(),
                ))
            }),
            on_datagram_batch: Arc::new(move |batch| {
                let _ = rx_tx.send(batch);
            }),
            on_disconnect: Arc::new(move |reason| {
                let _ = disc_tx.send(reason);
            }),
        })
        .expect("IPv6 Fake-TCP dial");

        let pkt = make_test_ipv4_pkt(b"trigger-rst");
        for w in link.encode(&pkt).unwrap() {
            assert!(wire.send(&w));
        }

        // First we receive the echoed payload, then the server's exact-seq RST fires on_disconnect!
        let echo_batch = rx_rx
            .recv_timeout(Duration::from_secs(2))
            .expect("echo batch before RST");
        assert!(!echo_batch.is_empty());

        let reason = disc_rx
            .recv_timeout(Duration::from_secs(2))
            .expect("peer RST must fire on_disconnect");
        assert!(reason.contains("RST"), "unexpected disconnect reason: {reason}");
    }
}
