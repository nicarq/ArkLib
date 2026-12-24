#!/usr/bin/env python3
"""Write params.txt for annealed.c (hr.md Sections 3 to 5).

Contents: the colex cylinders of the L0-L3 support law, the exact digit laws, and the L3 factors
Psi(h) (two top rows, Lemma 3.4) and Bin_k(h) (binary row, Lemma 3.5) on a grid of h.

Rounding: every number is written as the smallest double >= an exact rational (hex float).
Exponentials use budget.exp_enc (192-bit upward enclosures); -log(1-x)/2 uses its Taylor series
with the geometric remainder. Nothing here is sampled.

Usage: python3 -I mkparams.py > params.txt
"""
import math
import sys
from fractions import Fraction as F
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "budget"))
import budget as b  # noqa: E402

D = 128
H3 = [F(n, 1000) for n in range(30, 61)]
H5 = [F(n, 10000) for n in range(40, 301, 5)]
S2_CELL_ENERGY = 14336
S2_ROWS = 30
TOP_CELL_MAX = 224 * 64


def up(fr):
    fr = F(fr)
    x = float(fr)
    if F(x) < fr:
        x = math.nextafter(x, math.inf)
    return x.hex()


def rup(v):
    return b.mant(F(v), 192, True)


def neg_half_log1m_hi(x):
    """Upper bound on -log(1-x)/2 for 0 <= x < 1."""
    x = F(x)
    assert 0 <= x < 1
    s, term = F(0), F(1)
    n_max = 80
    for n in range(1, n_max + 1):
        term = rup(term * x)
        s += term / n
    s += rup(term * x) / ((n_max + 1) * (1 - x))
    return s / 2


def uniform(lo, hi):
    n = hi - lo + 1
    return {v: F(1, n) for v in range(lo, hi + 1)}


def field_laws(base, depth):
    laws = b.field_stats(base, depth)[2]
    return [{v: F(c, b.Q) for v, c in law.items()} for law in laws]


def coord_kind(x):
    return 0 if (x < 16 or 64 <= x < 80) else (1 if x < 64 else 2)


def psi(h):
    """Lemma 3.4: E exp(h Y) for the two top rows of S_3, every legal S_2 and every legal top cell."""
    lam = h * h / 2
    V = 256
    elv = b.exp_hi(lam * V)
    beta = rup((elv - 1) / V)
    ratio = max(F(kk, a) for _, a, kk, _ in b.CYL[:2])
    gam = rup(beta * ratio)
    W = F(0)
    for fx, a, kk, w in b.CYL:
        excess = max(F(0), beta * F(kk, a) - gam) * TOP_CELL_MAX
        W += w * b.exp_hi(rup((elv - 1) * (1 - F(kk, a)) * len(fx) + excess))
    W = rup(W)
    g2 = rup((gam + 2 * gam * gam) / 32768)
    T = 2 * 31 * S2_ROWS * S2_CELL_ENERGY
    x = rup(2 * g2 * T)
    if x >= 1:
        return None
    lg = rup(112 * gam + 208 * gam * gam + neg_half_log1m_hi(x))
    return rup(W * W * b.exp_hi(lg)), dict(gamma=float(gam), x=float(x), W=float(W))


def bin_factor(h, k, ch1, ch2):
    """Lemma 3.5: E exp(h B_k) for the binary row, worst case over legal binary cells."""
    tot = F(0)
    for fx, a, kk, w in b.CYL:
        m = [ch2 if coord_kind((k - i) % D) == 1 else ch1 for i in range(D)]
        mean = rup(sum(m[:a]) / a)
        p = F(1)
        for _ in range(kk):
            p = rup(p * mean)
        for f in fx:
            p = rup(p * m[f])
        tot += w * p
    return rup(tot)


def main():
    out = []
    cyl = b.CYL
    out.append(f"cyl {len(cyl)}")
    for fx, a, kk, w in cyl:
        out.append(f"{a} {kk} {up(w)} {up(F(1, comb(a, kk)))} {len(fx)} " + " ".join(map(str, fx)))
    laws = {"U16": uniform(-8, 7), "U3": uniform(-16, 15), "U64": uniform(-32, 31)}
    for d, law in enumerate(field_laws(16, 8)):
        laws[f"F16_{d}"] = law
    for d, law in enumerate(field_laws(64, 6)):
        laws[f"F64_{d}"] = law
    for name, law in laws.items():
        assert sum(law.values()) == 1
        lo, hi = min(law), max(law)
        out.append(f"law {name} {lo} {hi}")
        out.append(" ".join(up(law.get(v, 0)) for v in range(lo, hi + 1)))
    dens = F(25, 12)
    out.append(f"dens7 {up(dens ** 7)}")
    rows3 = []
    for h in H3:
        r = psi(h)
        if r is None:
            continue
        ps, info = r
        ch1, ch2 = b.cosh_hi(h), b.cosh_hi(2 * h)
        bins = [bin_factor(h, k, ch1, ch2) for k in range(D)]
        rows3.append((h, ps, bins, info))
    out.append(f"h3 {len(rows3)}")
    for h, ps, bins, info in rows3:
        out.append(f"{up(h)} {up(b.exp_hi(-h))} {up(b.exp_hi(h))} {up(ps)} " + " ".join(up(x) for x in bins))
        print(f"# h={float(h):.3f} Psi<={float(ps):.6f} gamma={info['gamma']:.3e} 2g''T={info['x']:.4f} W={info['W']:.6f} "
              f"Bin in [{float(min(bins)):.5f},{float(max(bins)):.5f}]", file=sys.stderr)
    out.append(f"h5 {len(H5)}")
    for h in H5:
        out.append(f"{up(h)} {up(b.exp_hi(-h))} {up(b.exp_hi(h))}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
