#!/usr/bin/env python3
"""Exact rational replay of the Lean certificate `BinQ` of TopRows.lean (slice 2).

Checks BinQ(h, k) <= the Bin_k(h) double of hr/params.txt for h = 0.043, 0.046, 0.047 and all k,
and with --emit writes the three tables as Lean list literals to bin_tables.lean, the text of
`binTable43`, `binTable46` and `binTable47`.
Run: python3 -I bin_cert.py [--emit]
"""
import sys
from fractions import Fraction as F
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent / "budget"))
import budget as b  # noqa: E402

GRID = 2 ** 80


def rnd(x):
    x = F(x)
    return F(-((-x.numerator * GRID) // x.denominator), GRID)


def c12(x):
    return (1 + x**2 / 2 + x**4 / 24 + x**6 / 720 + x**8 / 40320 + x**10 / 3628800
            + x**12 * 13 / (479001600 * 12))


def kind1(k, f):
    x = (k + 128 - f) % 128
    return 16 <= x < 64


def bin_q(ch1, ch2, k):
    tot = F(0)
    for fx, a, kk, _ in b.CYL:
        n2 = sum(1 for i in range(a) if kind1(k, i))
        mean = (n2 * ch2 + (a - n2) * ch1) / a
        p = mean ** kk
        for f in fx:
            p *= ch2 if kind1(k, f) else ch1
        tot += comb(a, kk) * p
    return tot / 2**98


def main():
    lines = (HERE.parent.parent / "hr" / "params.txt").read_text().split("\n")
    start = next(i for i, l in enumerate(lines) if l.startswith("h3 "))
    out = []
    for l in lines[start + 1:start + 32]:
        f = l.split()
        n = round(float.fromhex(f[0]) * 1000)
        if n not in (43, 46, 47):
            continue
        h = F(n, 1000)
        ch1, ch2 = rnd(c12(h)), rnd(c12(2 * h))
        tbl = [F(float.fromhex(x)) for x in f[4:4 + 128]]
        worst = min((tbl[k] - bin_q(ch1, ch2, k)) / tbl[k] for k in range(128))
        print(f"h={n}/1000 all<=: {worst >= 0} min relative room {float(worst):.3e} "
              f"Bin in [{float(min(tbl)):.6f}, {float(max(tbl)):.6f}]")
        items = ", ".join(f"{t.numerator} / {t.denominator}" for t in tbl)
        body = "[" + items + "]"
        wrapped, line = [], "  "
        for tok in body.split(", "):
            piece = tok + ", "
            if len(line) + len(piece) > 98:
                wrapped.append(line.rstrip())
                line = "  "
            line += piece
        wrapped.append(line.rstrip().rstrip(","))
        out.append(f"/-- `Bin_k(h)` for `h = {n}/1000`, the doubles of `hr/params.txt`. -/\n"
                   f"def binTable{n} : List ℚ :=\n" + "\n".join(wrapped) + "\n")
    if "--emit" in sys.argv:
        (HERE / "bin_tables.lean").write_text("\n".join(out))


if __name__ == "__main__":
    main()
