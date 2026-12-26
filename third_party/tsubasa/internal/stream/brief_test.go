// SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0

package stream

import (
	"fmt"
	"testing"
	"testing/synctest"
	"time"
)

func TestBriefFlight(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		c := newConn(Config{
			Client: true, TailRepair: true, Overhead: 32,
			Reads312: func() bool { return true },
			Send:     func(uint8, []byte, bool) error { return nil },
		})
		c.loss.share, c.loss.seen = 0.3, lossSpan
		st, err := c.Open("x:1")
		if err != nil {
			t.Fatal(err)
		}
		now := time.Now()
		c.sendAll(now)
		for _, n := range []int{350, 450, 550} {
			if err := st.SendDatagram(make([]byte, n)); err != nil {
				t.Fatal(err)
			}
			sendNext(c, now, 1200)
		}
		if len(c.briefs) != 1 {
			t.Fatalf("got %d brief stripes, want one", len(c.briefs))
		}
		s := c.briefs[0]
		now = now.Add(briefSpan)
		c.onTimers(now)
		for i := 0; i < 32 && len(s.reps) < 2; i++ {
			if sent, _ := sendNext(c, now, 1200); !sent {
				break
			}
		}
		if len(s.members) < 2 || len(s.reps) < 2 {
			t.Fatal("need both members and repairs")
		}

		// Count from the records as before, including when only one list is whole.
		check := func() {
			t.Helper()
			want := 0
			for _, p := range s.members[len(s.members)-s.fly:] {
				want += p.size + c.cfg.Overhead
			}
			for _, p := range s.reps[len(s.reps)-s.repFly:] {
				want += p.size + c.cfg.Overhead
			}
			c.briefStale = true
			if got := c.briefFlight(); got != want {
				t.Fatalf("%d members and %d repairs in flight: got %d bytes, want %d", s.fly, s.repFly, got, want)
			}
		}
		for s.fly = 0; s.fly <= len(s.members); s.fly++ {
			for s.repFly = 0; s.repFly <= len(s.reps); s.repFly++ {
				check()
			}
		}
		s.fly = len(s.members)
		c.halve(s)
		check()
	})
}

// A report has passed half the first stripe, but none of the later ones.
func BenchmarkBriefFlight(b *testing.B) {
	for _, n := range []int{1, 20, 98} {
		b.Run(fmt.Sprintf("stripes=%d", n), func(b *testing.B) {
			c := newConn(Config{Overhead: 32})
			for i := 0; i < n; i++ {
				s := &stripe{brief: true}
				c.briefs = append(c.briefs, s)
				for j := 0; j < stripeMax; j++ {
					p := &sentPacket{size: 64 + j}
					c.stripeAdd(s, p, make([]byte, p.size), 0, true, true)
				}
				if i == 0 {
					s.fly /= 2
				}
			}
			b.ReportAllocs()
			for b.Loop() {
				c.briefStale = true
				c.briefFlight()
			}
		})
	}
}
