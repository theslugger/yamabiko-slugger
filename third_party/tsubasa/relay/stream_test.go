// SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0

package relay

import (
	"bytes"
	"context"
	"net"
	"net/netip"
	"testing"
	"time"

	"github.com/AFK-in-RL/tsubasa/crypto"
	"github.com/AFK-in-RL/tsubasa/link"
	"github.com/AFK-in-RL/tsubasa/sizing"
	"github.com/AFK-in-RL/tsubasa/streamconn"
)

type trackingListener struct {
	net.Listener
	accepted chan net.Conn
}

func (l *trackingListener) Accept() (net.Conn, error) {
	c, err := l.Listener.Accept()
	if err == nil {
		l.accepted <- c
	}
	return c, err
}

// TestStreamTransportEcho runs the TCP/stream fallback end-to-end: a client and
// server over a loopback TCP connection, datagrams echoed through the upstream,
// including a payload large enough to be fragmented.
func TestStreamTransportEcho(t *testing.T) {
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()

	cfg := Config{
		PSK:     crypto.DerivePSK("stream transport test pre-shared key, long enough"),
		Win:     sizing.Window{Lo: 312, Hi: 532},
		MaxWire: 1452,
		Policy:  sizing.Auto,
		Idle:    30 * time.Second,
	}
	echo := startEcho(ctx, t)

	ln, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer ln.Close()
	go NewStreamServer(ln, echo, cfg).Run(ctx)

	app := &chanApp{in: make(chan []byte, 4), out: make(chan []byte, 4)}
	cli := NewStreamClient(app, StreamDialer(ln.Addr().String(), nil), cfg)
	if err := cli.Start(ctx); err != nil {
		t.Fatalf("stream client start: %v", err)
	}

	for _, n := range []int{1, 50, 500, 533, 1500, 8000} { // 533/8000 force pad/split
		msg := make([]byte, n)
		for i := range msg {
			msg[i] = byte(i*7 + n)
		}
		app.in <- msg
		select {
		case got := <-app.out:
			if !bytes.Equal(got, msg) {
				t.Errorf("n=%d echo mismatch: got %d bytes", n, len(got))
			}
		case <-time.After(3 * time.Second):
			t.Fatalf("n=%d: no echo within 3s", n)
		}
	}
}

func TestStreamClientSwitchCurrentExitIsNoop(t *testing.T) {
	c := &StreamClient{}
	if err := c.SwitchTo(0); err != nil {
		t.Fatalf("SwitchTo(0): %v", err)
	}
	if err := c.SwitchTo(1); err == nil {
		t.Fatal("SwitchTo(1) unexpectedly succeeded on a single-exit stream client")
	}
}

func TestStreamClientRejectsMissingDependencies(t *testing.T) {
	if err := (&StreamClient{}).Start(context.Background()); err == nil {
		t.Fatal("Start accepted a nil application and dialer")
	}
	c := &StreamClient{app: &chanApp{in: make(chan []byte), out: make(chan []byte)}}
	if err := c.Start(context.Background()); err == nil {
		t.Fatal("Start accepted a nil dialer")
	}
	if c.started.Load() {
		t.Fatal("validation failure consumed the stream client's one-shot Start")
	}
	if err := (&StreamServer{}).Run(context.Background()); err == nil {
		t.Fatal("Run accepted a nil listener")
	}
}

func TestStreamClientReconnectsAfterConnectionLoss(t *testing.T) {
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	cfg := Config{
		PSK: crypto.DerivePSK("stream reconnect test pre-shared key, long enough"),
		Win: sizing.Window{Lo: 312, Hi: 532}, MaxWire: 1452, Policy: sizing.Auto,
		Idle: 30 * time.Second,
	}
	echo := startEcho(ctx, t)
	base, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer base.Close()
	ln := &trackingListener{Listener: base, accepted: make(chan net.Conn, 4)}
	go NewStreamServer(ln, echo, cfg).Run(ctx)

	app := &chanApp{in: make(chan []byte, 8), out: make(chan []byte, 8)}
	client := NewStreamClient(app, StreamDialer(base.Addr().String(), nil), cfg)
	if err := client.Start(ctx); err != nil {
		t.Fatal(err)
	}
	var first net.Conn
	select {
	case first = <-ln.accepted:
	case <-time.After(2 * time.Second):
		t.Fatal("server did not accept initial stream")
	}
	app.in <- []byte("before")
	select {
	case got := <-app.out:
		if !bytes.Equal(got, []byte("before")) {
			t.Fatalf("initial echo = %q", got)
		}
	case <-time.After(2 * time.Second):
		t.Fatal("initial stream did not echo")
	}
	_ = first.Close()
	select {
	case <-ln.accepted:
	case <-time.After(3 * time.Second):
		t.Fatal("client did not reconnect")
	}
	app.in <- []byte("after")
	select {
	case got := <-app.out:
		if !bytes.Equal(got, []byte("after")) {
			t.Fatalf("post-reconnect echo = %q", got)
		}
	case <-time.After(3 * time.Second):
		t.Fatal("reconnected stream did not echo")
	}
}

func TestStreamHubSlowPeerDoesNotBlockOtherClients(t *testing.T) {
	ctx, cancel := context.WithCancel(context.Background())
	dev := &fakeDevice{reads: make(chan []byte, 4), wrote: make(chan []byte, 4), done: make(chan struct{})}
	hub := newTunHub(dev)
	serverConn, clientConn := net.Pipe()
	cfg := probeCfg()
	srv := newStreamServerHub(nil, hub, cfg)
	serveDone, hubDone := make(chan struct{}), make(chan struct{})
	go func() { srv.serve(ctx, serverConn); close(serveDone) }()
	go func() { _ = hub.run(ctx); close(hubDone) }()
	defer func() {
		cancel()
		clientConn.Close()
		serverConn.Close()
		close(dev.done)
		<-serveDone
		<-hubDone
	}()
	cli := NewStreamClient(nil, func(context.Context) (net.Conn, error) { return clientConn, nil }, cfg)
	session, err := cli.connect(ctx)
	if err != nil {
		t.Fatal(err)
	}
	wires, err := session.link.Encode(ipPacket("10.9.0.2", "1.1.1.1"))
	if err != nil {
		t.Fatal(err)
	}
	for _, w := range wires {
		if err := session.sc.WriteMsg(w); err != nil {
			t.Fatal(err)
		}
	}
	select {
	case <-dev.wrote:
	case <-time.After(time.Second):
		t.Fatal("client did not register")
	}
	fast := make(chan []byte, 1)
	hub.register(netip.MustParseAddr("10.9.0.3"), "fast", func(p []byte) { fast <- p })
	// This stream peer stops reading completely. Its first reply blocks a
	// synchronous net.Pipe write, but another client's reply must still pass.
	dev.reads <- ipPacket("1.1.1.1", "10.9.0.2")
	dev.reads <- ipPacket("1.1.1.1", "10.9.0.3")
	select {
	case <-fast:
	case <-time.After(time.Second):
		t.Fatal("slow stream peer blocked the shared TUN reader")
	}
}

func TestStreamClientHandshakeWriteHasDefaultTimeout(t *testing.T) {
	t.Parallel()
	a, b := net.Pipe()
	defer a.Close()
	defer b.Close() // peer never reads the client hello
	cli := NewStreamClient(nil, func(context.Context) (net.Conn, error) { return a, nil }, probeCfg())
	done := make(chan error, 1)
	go func() { _, err := cli.connect(context.Background()); done <- err }()
	select {
	case err := <-done:
		if err == nil {
			t.Fatal("silent peer completed handshake")
		}
	case <-time.After(streamHandshakeTimeout + 2*time.Second):
		t.Fatal("handshake write exceeded default timeout")
	}
}

func TestStreamServerHandshakeWriteHasDefaultTimeout(t *testing.T) {
	t.Parallel()
	a, b := net.Pipe()
	defer a.Close()
	defer b.Close()
	cfg := probeCfg()
	done := make(chan struct{})
	go func() { NewStreamServer(nil, nil, cfg).serve(context.Background(), a); close(done) }()
	init, err := crypto.NewInitiator(cfg.PSK)
	if err != nil {
		t.Fatal(err)
	}
	hello, err := init.Hello()
	if err != nil {
		t.Fatal(err)
	}
	if err := streamconn.New(b, maxDatagram).WriteMsg(hello); err != nil {
		t.Fatal(err)
	}
	// A valid peer that never reads the response cannot occupy a handler forever.
	select {
	case <-done:
	case <-time.After(streamHandshakeTimeout + 2*time.Second):
		t.Fatal("server handshake write exceeded default timeout")
	}
}

func TestRunTripleTunServerSharesHubAndUsers(t *testing.T) {
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()

	dev := &fakeDevice{reads: make(chan []byte, 16), wrote: make(chan []byte, 16), done: make(chan struct{})}

	udpSock, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1), Port: 0})
	if err != nil {
		t.Fatal(err)
	}
	defer udpSock.Close()

	ftSock, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1), Port: 0})
	if err != nil {
		t.Fatal(err)
	}
	defer ftSock.Close()

	tcpLn, err := net.Listen("tcp4", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer tcpLn.Close()

	cfg := probeCfg()
	cfg.Users = NewUsers()
	errCh := make(chan error, 1)
	go func() {
		errCh <- RunTripleTunServer(ctx, udpSock, tcpLn, ftSock, dev, cfg)
	}()

	// Verify both UDP client (10.9.0.2) and TCP stream client (10.9.0.3) reach the shared TUN hub.
	udpApp := &chanApp{in: make(chan []byte, 4), out: make(chan []byte, 4)}
	udpCli := NewPacketClient(udpApp, []*net.UDPAddr{udpSock.LocalAddr().(*net.UDPAddr)}, cfg, 0)
	if err := udpCli.Start(ctx); err != nil {
		t.Fatalf("UDP client start: %v", err)
	}

	tcpApp := &chanApp{in: make(chan []byte, 4), out: make(chan []byte, 4)}
	tcpCli := NewStreamClient(tcpApp, StreamDialer(tcpLn.Addr().String(), nil), cfg)
	if err := tcpCli.Start(ctx); err != nil {
		t.Fatalf("TCP stream client start: %v", err)
	}

	pUDP := ipPacket("10.9.0.2", "1.1.1.1")
	pTCP := ipPacket("10.9.0.3", "8.8.8.8")
	udpApp.in <- pUDP
	tcpApp.in <- pTCP

	got := 0
	for got < 2 {
		select {
		case <-dev.wrote:
			got++
		case <-time.After(3 * time.Second):
			t.Fatalf("only %d/2 packets reached shared TUN device", got)
		}
	}

	// Replies from TUN route back to the matching transport session.
	replyUDP := ipPacket("1.1.1.1", "10.9.0.2")
	replyTCP := ipPacket("8.8.8.8", "10.9.0.3")
	dev.reads <- replyUDP
	dev.reads <- replyTCP

	select {
	case p := <-udpApp.out:
		if !bytes.Equal(p, replyUDP) {
			t.Fatalf("UDP client got wrong reply")
		}
	case <-time.After(3 * time.Second):
		t.Fatal("UDP client did not receive reply from shared TUN")
	}
	select {
	case p := <-tcpApp.out:
		if !bytes.Equal(p, replyTCP) {
			t.Fatalf("TCP stream client got wrong reply")
		}
	case <-time.After(3 * time.Second):
		t.Fatal("TCP stream client did not receive reply from shared TUN")
	}

	// Users control surface counts sessions across both UDP and StreamServer.
	users := cfg.Users.Users()
	if len(users) == 0 || users[0].Sessions < 2 {
		t.Fatalf("Users() = %+v, want >=2 active sessions across UDP+TCP", users)
	}

	cancel()
	close(dev.done)
	select {
	case err := <-errCh:
		if err != nil && err != context.Canceled {
			t.Fatalf("RunTripleTunServer err = %v", err)
		}
	case <-time.After(3 * time.Second):
		t.Fatal("RunTripleTunServer did not exit on cancel")
	}
}

// Regression test: serveHub used to set a one-shot write deadline (`now + idle`) on
// TUN replies without refreshing/clearing it for streamPulse keepalives. Once the
// session stayed quiet longer than `idle` after a reply, the next pulse keepalive
// failed with `i/o timeout`, killing the pulse writer and tearing down the session.
func TestStreamHubSurvivesIdleLongerThanIdleTimeout(t *testing.T) {
	ctx, cancel := context.WithCancel(context.Background())
	dev := &fakeDevice{reads: make(chan []byte, 8), wrote: make(chan []byte, 8), done: make(chan struct{})}
	hub := newTunHub(dev)
	ln, err := net.Listen("tcp4", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer ln.Close()

	cfg := probeCfg()
	cfg.Idle = 150 * time.Millisecond
	srv := newStreamServerHub(ln, hub, cfg)
	srv.beat = 500 * time.Millisecond

	srvDone, hubDone := make(chan struct{}), make(chan struct{})
	go func() { _ = srv.Run(ctx); close(srvDone) }()
	go func() { _ = hub.run(ctx); close(hubDone) }()
	defer func() {
		cancel()
		_ = ln.Close()
		close(dev.done)
		<-srvDone
		<-hubDone
	}()

	cli := NewStreamClient(nil, StreamDialer(ln.Addr().String(), nil), cfg)
	sess, err := cli.connect(ctx)
	if err != nil {
		t.Fatalf("connect: %v", err)
	}
	defer sess.conn.Close()

	// 1. Register client IP and trigger a TUN -> stream reply (which arms write timeout).
	wires, err := sess.link.Encode(ipPacket("10.9.0.22", "1.1.1.1"))
	if err != nil {
		t.Fatal(err)
	}
	for _, w := range wires {
		if err := sess.sc.WriteMsg(w); err != nil {
			t.Fatal(err)
		}
	}
	select {
	case <-dev.wrote:
	case <-time.After(2 * time.Second):
		t.Fatal("initial packet did not reach TUN")
	}

	reply1 := ipPacket("1.1.1.1", "10.9.0.22")
	dev.reads <- reply1
	buf := make([]byte, maxDatagram)
	if err := sess.conn.SetReadDeadline(time.Now().Add(2 * time.Second)); err != nil {
		t.Fatal(err)
	}
	gotReply := false
	for !gotReply {
		n, err := sess.sc.ReadMsg(buf)
		if err != nil {
			t.Fatalf("read reply1: %v", err)
		}
		evs, err := sess.link.Decode(buf[:n])
		if err != nil {
			t.Fatalf("decode reply1: %v", err)
		}
		for _, ev := range evs {
			if ev.Type == link.EventData && bytes.Equal(ev.Data, reply1) {
				gotReply = true
			}
		}
	}

	// 2. Stay quiet past cfg.Idle (150ms) but well below srv.beat (500ms) so the
	// silence detector has not timed out — previously serveHub's stale write deadline
	// expired here and killed streamPulse's writer goroutine on the next keepalive!
	t0 := time.Now()
	time.Sleep(250 * time.Millisecond)

	// Drain any packets emitted BEFORE the idle deadline expired (e.g. initial ACKs).
	_ = sess.conn.SetReadDeadline(time.Now().Add(30 * time.Millisecond))
	for {
		n, err := sess.sc.ReadMsg(buf)
		if err != nil {
			break
		}
		_, _ = sess.link.Decode(buf[:n])
	}

	// Ask the server a keepalive question; the server's streamPulse MUST answer it cleanly.
	if err := sess.sc.WriteMsg(sess.link.Keepalive()); err != nil {
		t.Fatalf("write post-idle keepalive: %v", err)
	}
	if err := sess.conn.SetReadDeadline(time.Now().Add(1 * time.Second)); err != nil {
		t.Fatal(err)
	}
	answered := false
	for !answered {
		n, err := sess.sc.ReadMsg(buf)
		if err != nil {
			t.Fatalf("session died / pulse did not answer after idle > cfg.Idle (at +%v): %v", time.Since(t0), err)
		}
		evs, err := sess.link.Decode(buf[:n])
		if err != nil {
			continue
		}
		for _, ev := range evs {
			if ev.Type == link.EventKeepalive || ev.Type == link.EventAnswer {
				answered = true
			}
		}
	}

	// 3. Verify bidirectional data still works on the exact same TCP connection.
	reply2 := ipPacket("8.8.8.8", "10.9.0.22")
	dev.reads <- reply2
	gotReply2 := false
	for !gotReply2 {
		n, err := sess.sc.ReadMsg(buf)
		if err != nil {
			t.Fatalf("read reply2 after idle: %v", err)
		}
		evs, err := sess.link.Decode(buf[:n])
		if err != nil {
			continue
		}
		for _, ev := range evs {
			if ev.Type == link.EventData && bytes.Equal(ev.Data, reply2) {
				gotReply2 = true
			}
		}
	}
}
