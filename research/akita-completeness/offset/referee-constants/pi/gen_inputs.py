#!/usr/bin/env python3
"""Independent inputs for the pi_3 / pi_5 recomputation (hr.md Sections 3 and 4).

Written from the statements in hr.md, not from budget.py or mkparams.py:
  * colex cylinders of the first 2^98 weight-31 supports of [0,128);
  * exact digit marginals of a uniform Z_q element after the L6 lift, by counting balanced digit tuples;
  * Psi(h) of Lemma 3.4 and Bin_k(h) of Lemma 3.5, in double precision (a check, not a proof).
Writes inputs.txt for pi35.c and compare.txt (agreement with the original params.txt).
"""
import math
import sys
from fractions import Fraction as F
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
Q = 2**32 - 99
D = 128


def colex_cylinders(total=2**98, k=31, n=128):
    out, fixed, rem, top = [], [], total, n
    for kk in range(k, 0, -1):
        cands = [a for a in range(kk, top) if comb(a, kk) <= rem]
        if not cands:
            fixed.append(None)
            continue
        a = max(cands)
        out.append((list(f for f in fixed if f is not None), a, kk, F(comb(a, kk), total)))
        rem -= comb(a, kk)
        fixed.append(a)
        top = a
        if rem == 0:
            break
    assert rem == 0
    return out


def lifted_window(b, depth):
    h = b // 2
    reach = (h - 1) * (b**depth - 1) // (b - 1)
    halfq = (Q - 1) // 2
    if halfq > reach:
        return reach - Q + 1, reach
    return -halfq, halfq


def count_le(positions, Y, b):
    """Number of balanced digit tuples on `positions` (digits in [-b/2, b/2-1]) with weighted sum <= Y."""
    if not positions:
        return 1 if Y >= 0 else 0
    h = b // 2
    p, rest = positions[0], positions[1:]
    lo_r = -h * sum(b**i for i in rest)
    hi_r = (h - 1) * sum(b**i for i in rest)
    full = b ** len(rest)
    tot = 0
    for d in range(-h, h):
        y = Y - d * b**p
        if y >= hi_r:
            tot += full
        elif y >= lo_r:
            tot += count_le(rest, y, b)
    return tot


def digit_law(b, depth, k):
    lo, hi = lifted_window(b, depth)
    h = b // 2
    rng_lo = -h * (b**depth - 1) // (b - 1)
    rng_hi = (h - 1) * (b**depth - 1) // (b - 1)
    assert rng_lo <= lo and hi <= rng_hi and hi - lo + 1 == Q
    others = sorted((i for i in range(depth) if i != k), reverse=True)
    law = {}
    for v in range(-h, h):
        c = count_le(others, hi - v * b**k, b) - count_le(others, lo - 1 - v * b**k, b)
        if c:
            law[v] = F(c, Q)
    assert sum(law.values()) == 1
    return law


def is_pair_first(x):
    return 16 <= x < 64


def main():
    cyl = colex_cylinders()
    lines = [f"cyl {len(cyl)}"]
    for fx, a, kk, w in cyl:
        lines.append(f"{a} {kk} {float(w)!r} {1.0 / comb(a, kk)!r} {len(fx)} " + " ".join(map(str, fx)))
    laws = {"U16": {v: F(1, 16) for v in range(-8, 8)}, "U3": {v: F(1, 32) for v in range(-16, 16)},
            "U64": {v: F(1, 64) for v in range(-32, 32)}}
    for k in range(8):
        laws[f"F16_{k}"] = digit_law(16, 8, k)
    for k in range(6):
        laws[f"F64_{k}"] = digit_law(64, 6, k)
    for name, law in laws.items():
        lo, hi = min(law), max(law)
        lines.append(f"law {name} {lo} {hi} " + " ".join(repr(float(law.get(v, 0))) for v in range(lo, hi + 1)))

    # Psi(h), Lemma 3.4, and Bin_k(h), Lemma 3.5, for h = 0.030 .. 0.060.
    ratio = max(kk / a for _, a, kk, _ in cyl[:2])
    psis, bins = [], []
    h3 = [n / 1000 for n in range(30, 61)]
    for h in h3:
        lam = h * h / 2
        beta = math.expm1(256 * lam) / 256
        gam = beta * ratio
        W = sum(float(w) * math.exp(256 * beta * (1 - kk / a) * len(fx) + max(0.0, beta * kk / a - gam) * 224 * 64)
                for fx, a, kk, w in cyl)
        g2 = (gam + 2 * gam * gam) / 32768
        x = 2 * g2 * (2 * 31 * 30 * 14336)
        psi = W * W * math.exp(112 * gam + 208 * gam * gam - 0.5 * math.log1p(-x)) if x < 1 else math.inf
        psis.append(psi)
        row = []
        for k in range(D):
            m = [math.cosh(2 * h) if is_pair_first((k - i) % D) else math.cosh(h) for i in range(D)]
            tot = 0.0
            for fx, a, kk, w in cyl:
                mean = sum(m[:a]) / a
                tot += float(w) * mean**kk * math.prod(m[f] for f in fx)
            row.append(tot)
        bins.append(row)
    lines.append(f"h3 {len(h3)}")
    for h, ps, row in zip(h3, psis, bins):
        lines.append(f"{h!r} {ps!r} " + " ".join(repr(v) for v in row))
    h5 = [n / 10000 for n in range(40, 301, 5)]
    lines.append(f"h5 {len(h5)} " + " ".join(repr(h) for h in h5))
    (HERE / "inputs.txt").write_text("\n".join(lines) + "\n")

    # Compare with the original params.txt (written by hr/mkparams.py from budget.py).
    orig = (HERE.parent.parent / "hr" / "params.txt").read_text().split()
    rep = []
    i = orig.index("cyl")
    n = int(orig[i + 1])
    j = i + 2
    ocyl = []
    for _ in range(n):
        a, kk = int(orig[j]), int(orig[j + 1])
        w = float.fromhex(orig[j + 2])
        nf = int(orig[j + 4])
        fx = list(map(int, orig[j + 5:j + 5 + nf]))
        ocyl.append((fx, a, kk, w))
        j += 5 + nf
    same = len(ocyl) == len(cyl) and all(of == fx and oa == a and okk == kk and abs(ow - float(w)) <= 1e-15 * float(w)
                                           for (of, oa, okk, ow), (fx, a, kk, w) in zip(ocyl, cyl))
    rep.append(f"colex cylinders: {len(cyl)}, identical to params.txt: {same}; weight beyond cylinder 7 = {float(sum(c[3] for c in cyl[8:])):.6e}")
    worst = 0.0
    while j < len(orig):
        if orig[j] == "law":
            name, lo, hi = orig[j + 1], int(orig[j + 2]), int(orig[j + 3])
            vals = [float.fromhex(t) for t in orig[j + 4:j + 4 + hi - lo + 1]]
            mine = laws[name]
            assert min(mine) == lo and max(mine) == hi, name
            for v, o in zip(range(lo, hi + 1), vals):
                worst = max(worst, abs(o - float(mine.get(v, 0))))
            j += 4 + hi - lo + 1
        elif orig[j] == "h3":
            nh = int(orig[j + 1])
            j += 2
            dpsi = dbin = 0.0
            for t in range(nh):
                h = float.fromhex(orig[j])
                ps = float.fromhex(orig[j + 3])
                ob = [float.fromhex(x) for x in orig[j + 4:j + 4 + D]]
                idx = h3.index(round(h, 3))
                dpsi = max(dpsi, abs(ps / psis[idx] - 1))
                dbin = max(dbin, max(abs(x / y - 1) for x, y in zip(ob, bins[idx])))
                j += 4 + D
            rep.append(f"Psi(h): {nh} grid points, max relative difference to params.txt {dpsi:.2e}")
            rep.append(f"Bin_k(h): max relative difference to params.txt {dbin:.2e}")
        else:
            j += 1
    rep.append(f"digit laws U16, U3, U64, F16_0..7, F64_0..5: max absolute difference to params.txt {worst:.2e}")
    rep.append(f"Psi at h=0.044..0.048: " + ", ".join(f"{psis[h3.index(h)]:.6f}" for h in (0.044, 0.045, 0.046, 0.047, 0.048)))
    (HERE / "compare.txt").write_text("\n".join(rep) + "\n")
    print("\n".join(rep))


if __name__ == "__main__":
    main()
