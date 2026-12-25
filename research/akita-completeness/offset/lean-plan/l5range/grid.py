#!/usr/bin/env python3
"""Replay finish.odd_worst at cap_L4 = 776,026,197 and print, for each grid point, the h that
attains B(phi(z)).  Usage: python3 -I grid.py"""
import sys
from fractions import Fraction as F
from pathlib import Path

sys.dont_write_bytecode = True
OFF = Path(__file__).resolve().parents[2]
for sub in ("budget", "hr"):
    sys.path.insert(0, str(OFF / sub))
import budget as b  # noqa: E402
import finish as fin  # noqa: E402

CAP = 776026197


def main():
    _, ks, even = fin.read_logs()
    rows = []
    for h, k in ks:
        kappa = b.mant((b.cosh_hi(64 * h) - 1) / 4096, 192, True)
        rows.append((h, b.mant(128 * fin.DENS7 * k, 192, True), b.mant(F(31, 128) * kappa, 192, True)))
    n = 160
    cap = F(CAP)
    z1 = cap / 10**5
    grid = sorted({F(int(z1 * (cap / z1) ** (i / n))) for i in range(n)} | {cap})
    used = {}
    G = []
    for z in grid:
        E = fin.phi(z)
        best, bi = F(1), None
        for i, (h, pre, c) in enumerate(rows):
            v = pre * b.exp_hi(b.mant(c * E, 192, True))
            if v < best:
                best, bi = v, i
        G.append(best)
        used[bi] = used.get(bi, 0) + 1
    ratio = max(G[i + 1] / grid[i] for i in range(len(grid) - 1))
    odd = 64 * G[0] + cap * ratio
    print("grid points", len(grid), "first", grid[0], "last", grid[-1])
    print("used h indices -> count:", sorted(used.items(), key=lambda t: (t[0] is None, t[0])))
    print("h used:", [float(rows[i][0]) for i in sorted(k for k in used if k is not None)])
    print("odd", float(odd), "64*G0", float(64 * G[0]), "ratio term", float(cap * ratio))
    am = max(range(len(grid) - 1), key=lambda i: G[i + 1] / grid[i])
    print("argmax ratio index", am, "z_i", grid[am], "z_{i+1}", grid[am + 1], "G_{i+1}", float(G[am + 1]))
    print("EVEN", float(even))


main()
