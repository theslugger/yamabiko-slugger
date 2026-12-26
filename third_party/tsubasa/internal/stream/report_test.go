// SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0

package stream

import (
	"fmt"
	"testing"
	"time"
)

// A report sent by itself, with the usual stripe limit and with a longer
// list as sent every so often to a peer that reads it.
func BenchmarkSendReport(b *testing.B) {
	for _, n := range []int{1, stripesNamed, 4 * stripesNamed} {
		b.Run(fmt.Sprintf("stripes=%d", n), func(b *testing.B) {
			c := newConn(Config{
				Send:      func(uint8, []byte, bool) error { return nil },
				Reads312:  func() bool { return true },
				MaxPacket: func() int { return 1300 },
			})
			now := time.Now()
			c.arr.top, c.arr.topAt = uint64(256*n), now
			for i := range n {
				c.sets = append(c.sets, &recvSet{first: uint64(256*i + 2), got: 100})
			}
			b.ReportAllocs()
			for b.Loop() {
				c.ackNow, c.toldAll = true, time.Time{}
				if sent, _ := c.sendPacket(now, 1300, false); !sent {
					b.Fatal("report not sent")
				}
			}
		})
	}
}
