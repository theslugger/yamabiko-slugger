// SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0

package stream

import (
	"fmt"
	"testing"
)

func BenchmarkReadTally(b *testing.B) {
	for _, n := range []int{0, 1, 4, 16, stripesNamed, 4 * stripesNamed, stripesAll} {
		b.Run(fmt.Sprintf("stripes=%d", n), func(b *testing.B) {
			t := tally{largest: uint64(64*n + 1), settled: 1, next: 1}
			for i := range n {
				t.stripes = append(t.stripes, heldStripe{first: uint64(64*i + 1), whole: i%3 == 0, packets: 42, repairs: 3})
			}
			body := appendTally(nil, &t)[1:] // the caller consumes the frame type
			b.ReportAllocs()
			for b.Loop() {
				r := reader{b: body}
				if got := readTally(&r); got == nil || len(got.stripes) != n || len(r.b) != 0 {
					b.Fatal("could not read tally")
				}
			}
		})
	}
}
