#!/usr/bin/env python3
"""Energy chain of budget.py with extra range charges r3 (L3), r4 (L4 look-ahead) and r5 (L5).

Usage: python3 chain.py [r3 r4 r5 ...]  (no arguments: the tolerance tables of range.md).
c0 at the chosen integer thresholds is exact (Fraction arithmetic of budget.c0s); the
threshold search is float, as in budget.optimise. The L3 digits stay in [-16,15], so the
L4 encoding charge is the published-interval one (unit 16, offset averaged).
"""
import sys
from fractions import Fraction as F
from math import floor, log
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "budget"))
import budget as b  # noqa: E402

E3 = 22750000
C1E, H1E, CUT1 = b.encoding_bound(True)
EPS_EXACT = b.make_eps(C1E, H1E, CUT1)
# Cap factors priced in offset/pricing/fixed_caps.tsv: same rank and bytes; L5 x2 lowers bits 195.8 -> 184.2.
SCALES = (("published", (1, 1, 1)), ("L5 x1.05", (1, F(105, 100), 1)), ("L5 x1.1", (1, F(11, 10), 1)),
          ("L4 x1.02, L5 x1.1", (F(102, 100), F(11, 10), 1)), ("L5 x2", (1, 2, 1)))
TARGET = {4096: F(128) * F(6931471805599453, 10**16) / 4096, 65536: F(128) * F(6931471805599453, 10**16) / 65536}


def c0(scale, r3, r4, r5):
    s4, s5, sT = scale
    caps = {"L4": floor(b.CAP["L4"] * s4), "L5": floor(b.CAP["L5"] * s5), "T": floor(b.CAP["T"] * sT)}
    st = b.stage_inputs(caps, E3)
    g8 = float(b.g_rows(8))
    ch, hh = float(C1E), float(H1E)

    def epsf(e):
        return min(256 * hh, 256 * ch + e / CUT1 * (hh - ch)) + float(r4) / g8

    th = b.optimise(caps, st, epsf, float(r3), float(r5))

    def eps_x(e):
        return EPS_EXACT(e) + F(r4) / b.g_rows(8)

    vals, _ = b.c0s(caps, st, eps_x, *th, r3=F(r3), r5=F(r5))
    return min(vals.values()), vals, th


def max_r3(scale, r4, r5, target):
    lo, hi = 0.0, 1.0
    if c0(scale, 0, r4, r5)[0] < target:
        return None
    for _ in range(30):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if c0(scale, F(mid).limit_denominator(10**9), r4, r5)[0] >= target else (lo, mid)
    return lo


def main():
    if len(sys.argv) > 1:
        a = [F(x) for x in sys.argv[1:]]
        for i in range(0, len(a), 3):
            for name, sc in SCALES:
                m, vals, th = c0(sc, *a[i:i + 3])
                print(f"r3={float(a[i]):.4f} r4={float(a[i+1]):.4f} r5={float(a[i+2]):.4f} {name}: c0 = {float(m):.5f} "
                      f"(E* {th}); exhaustion 4096: {fail(m, 4096)}, 65536: {fail(m, 65536)}")
        return
    print("# Largest L3 range charge r3 that keeps every stage at c0 >= target (4096 tries: 0.021661; 65536 tries: 0.001354)")
    print("# r4 = 0.01 charges the L4 look-ahead test F5 <= beta5")
    for name, sc in SCALES:
        for r5 in (0, 0.02, 0.03, 0.05, 0.15, 0.3):
            row = []
            for n in (4096, 65536):
                r = max_r3(sc, F(1, 100), r5, TARGET[n])
                row.append("none" if r is None else f"{r:.4f}")
            print(f"{name:20s} r5={r5:<5}: max r3 at 4096 tries {row[0]:>7s}; at 65536 tries {row[1]:>7s}")


def fail(m, n):
    if m <= 0:
        return "none"
    return f"2^-{float(n * m) / log(2):.1f}"


if __name__ == "__main__":
    main()
