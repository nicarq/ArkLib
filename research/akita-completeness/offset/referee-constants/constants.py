#!/usr/bin/env python3
"""Independent recomputation of cited constants of completeness-final.md (referee-constants.md).

Written from the statements in the notes, not from budget.py, chain.py, v2.py or the archive scripts.
Exact Fractions where the arithmetic is rational; Decimal at 60 digits (correctly rounded exp) for exponentials.
Run: python3 -I constants.py > constants.log
"""
import json
import math
from decimal import Decimal as Dec, getcontext
from fractions import Fraction as F
from math import comb, isqrt
from pathlib import Path

getcontext().prec = 60
HERE = Path(__file__).resolve().parent
Q = 2**32 - 99


def dec(x):
    x = F(x)
    return Dec(x.numerator) / Dec(x.denominator)


def colex(total=2**98, k=31, n=128):
    out, fixed, rem, top = [], [], total, n
    for kk in range(k, 0, -1):
        cands = [a for a in range(kk, top) if comb(a, kk) <= rem]
        if not cands:
            continue
        a = max(cands)
        out.append((tuple(fixed), a, kk, F(comb(a, kk), total)))
        rem -= comb(a, kk)
        fixed.append(a)
        top = a
        if rem == 0:
            break
    assert rem == 0
    return out


CYL = colex()


def cosh(x):
    return (x.exp() + (-x).exp()) / 2


# ---------------------------------------------------------------- 1. rho_2 (completeness.md Lemma 7.2, carry/argument.md)
def rho2(theta_up, theta_dn, offset=True):
    def m(theta):
        c = cosh(16 * dec(theta))

        def one(n, k):
            p = min(Dec(1), Dec(56) / Dec(n))
            return c ** (31 - k) * (1 + p * (c - 1)) ** k

        mix = sum(dec(w) * one(a, kk) for _, a, kk, w in CYL)
        return max(mix, one(128, 31))

    us = range(-136, 120) if offset else [0]
    tu, td = dec(theta_up), dec(theta_dn)
    up = Dec(131072) * (-1912 * tu).exp() * (sum((tu * u).exp() for u in us) / len(us)) * m(theta_up) ** 30
    dn = Dec(131072) * (-2185 * td).exp() * (sum((-td * u).exp() for u in us) / len(us)) * m(theta_dn) ** 30
    return up, dn


def part_rho2():
    print("## 1. rho_2 (Lemma 7.2 of completeness.md)")
    a, b = rho2(F(18, 1000), F(206, 10000), offset=False)
    print(f"no offset, archive thetas 0.018 / 0.0206: {a + b:.10f}   (carry/argument.md: 0.0047198061)")
    up, dn = rho2(F(7, 400), F(39, 2000))
    cited = F(1712285877, 2 * 10**11)
    print(f"offset, theta 7/400 and 39/2000: upper {up:.9f}, lower {dn:.9f}, sum {up + dn:.12f}")
    print(f"cited rho_2 = {float(cited):.12f}; cited - recomputed = {dec(cited) - (up + dn):.3e}")
    best = min(((up_ + dn_), t1, t2) for t1 in range(160, 200) for t2 in range(180, 220)
               for up_, dn_ in [rho2(F(t1, 10000), F(t2, 10000))] if t1 % 5 == 0 and t2 % 5 == 0)
    print(f"best over theta grids of step 0.0005: {best[0]:.12f} at {best[1] / 10000}, {best[2] / 10000}")


# ---------------------------------------------------------------- 2. encoding charge eps(E*_4) (orbit.md, offset port)
ALPHA = F(12, 25)
LAM = F(31, 128)


def part_encoding():
    print("\n## 2. Encoding charge eps(E*_4) (orbit.md 'The encoding charge', thresholds averaged over u^(4) in [-32,31])")
    # one-row count polynomial in units of 16: [t^31] (1 + t(z^2 + z^-2))^48 (1 + t(z + 1/z))^32 (1 + 2t)^48
    poly = {(0, 0): 1}  # (power of t, power of z) -> count

    def mul(p, terms, times):
        for _ in range(times):
            nxt = {}
            for (t, z), c in p.items():
                for dt, dz, m in terms:
                    if t + dt <= 31:
                        nxt[(t + dt, z + dz)] = nxt.get((t + dt, z + dz), 0) + c * m
            p = nxt
        return p

    poly = mul(poly, [(0, 0, 1), (1, 2, 1), (1, -2, 1)], 48)
    poly = mul(poly, [(0, 0, 1), (1, 1, 1), (1, -1, 1)], 32)
    poly = mul(poly, [(0, 0, 1), (1, 0, 2)], 48)
    one = {z: c for (t, z), c in poly.items() if t == 31}
    shell = comb(128, 31) * 2**31
    assert sum(one.values()) == shell
    seven = {0: 1}
    for _ in range(7):
        nxt = {}
        for x, a in seven.items():
            for y, b in one.items():
                nxt[x + y] = nxt.get(x + y, 0) + a * b
        seven = nxt
    tot7 = shell**7

    def ehinge(d):  # upper bound on E(d + X)_+ for the last row X: |X| <= 62, E X^2 <= 224 lam, E|X| <= 8
        a = abs(d)
        if a == 0:
            extra = F(4)
        elif a < 62:
            extra = 224 * LAM / (8 * a)
        else:
            extra = F(0)
        return max(F(d), F(0)) + extra

    def tail(U, h):
        return sum(c * ehinge(16 * z - h) for z, c in seven.items()) / (tot7 * (U - h))

    shifts = range(-32, 32)
    pref = F(128) / ALPHA**7
    H = pref * sum(tail(2016 - u, 1968 - u) + tail(2081 + u, 2032 + u) for u in shifts) / 64
    r = F(10238, 10000)

    def C(k):
        return (r**k + r ** (-k)) / 2

    m = (C(32) - 1) / (32**2 * 7 * 128)
    rs = sum(r ** (-(2016 - u)) + r ** (-(2081 + u)) for u in shifts) / 64
    c = pref * rs * (1 + 224 * LAM * (C(62) - 1) / 62**2)
    cut = 7 * 224 * 256 * 90 // 100
    while c * (1 + m * cut) ** 217 > H:
        cut = cut * 95 // 100
    E4 = F(24558998)  # printed E*_4 = 24,558,997.5 rounded up to an integer; eps is nondecreasing in E
    eps = min(256 * H, 256 * c + F(E4, cut) * (H - c))
    print(f"H = {float(H):.6e} (256 H = {float(256 * H):.9f}); c = {float(c):.6e}; m = {float(m):.6e}; cut b = {cut:,}")
    print(f"check c (1 + m b)^217 <= H: {c * (1 + m * cut) ** 217 <= H}")
    print(f"eps(24,558,998 >= E*_4) = {float(eps):.12f}   (v2.log: 0.000157056, rounded up on 1e-9)")
    # unshifted, as orbit.md states it, for comparison with encoding.log 148352/10^9 at E* = 25,033,103
    H0 = pref * (tail(2016, 1968) + tail(2081, 2032))
    c0 = pref * (r ** (-2016) + r ** (-2081)) * (1 + 224 * LAM * (C(62) - 1) / 62**2)
    b0 = 361267
    print(f"unshifted (orbit.md): 256 H = {float(256 * H0):.9f} (orbit.md: < 0.000548083); "
          f"c (1 + m b)^217 <= H at b = 361,267: {c0 * (1 + m * b0) ** 217 <= H0}; "
          f"eps(25,033,103) = {float(min(256 * H0, 256 * c0 + F(25033103, b0) * (H0 - c0))):.9f} (orbit.md: 148352/10^9 = 0.000148352)")
    return eps


# ---------------------------------------------------------------- 3. g_k: certified alpha, annulus excess, pool run-out
def pool_len(w, u=5999, v=10000, rn=132, rd=100, scale=224, fail=161):
    """Port of akita-challenges sampler/stream.rs pool_len (read at HEAD 999b59f0, lines 532-610)."""
    def chern(b):
        bu, wv = b * u, w * v
        return bu > wv and (bu - wv) ** 2 >= scale * b * u * v
    hs = scale // 2
    least = max((w + hs + isqrt((2 * w + hs) * hs)) * v // u, w)
    while least > w and chern(least - 1):
        least -= 1
    while not chern(least):
        least += 1
    for ln in range(w.bit_length(), (least - 1).bit_length() + 1):
        lo, hi = max(w, 1 << (ln - 1)), min((1 << ln) - 1, least - 1)
        tail = (((w - 1) * ln + fail) * rd + rn - 1) // rn
        first = max(w - 1 + tail, lo)
        if first <= hi:
            return first
    return least


def part_gk():
    print("\n## 3. g_k = (1 - 2^-79)(1 - 0.00091)^k")
    bj = json.loads((HERE / "archive-rerun" / "bounds.json").read_text())["128"]["rational"]
    alpha, beta = F(bj["alpha"]), F(bj["one_frequency"])
    excess = 128 * beta / (2 * alpha)
    print(f"alpha (certificate.py, d = 128) = {float(alpha):.9f} >= 12/25: {alpha >= F(12, 25)}")
    print(f"beta (one frequency, annulus) = {float(beta):.6e}; excess d beta / (2 alpha) = {float(excess):.9f} <= 0.00091: {excess <= F(91, 100000)}")
    print(f"excess equals bounds.json 'excess': {excess == F(bj['excess'])}")
    # pool run-out per attempt at combined rate (12/25) * C(128,31) / 2^99
    p = F(12, 25) * F(comb(128, 31), 2**99)
    for stage, w in (("L4", 8), ("L5", 7), ("T", 5)):
        b = pool_len(w)
        out = sum(comb(b, j) * p**j * (1 - p) ** (b - j) for j in range(w))
        print(f"{stage}: W = {w}, pool {b}, run-out = 2^{math.log2(out.numerator) - math.log2(out.denominator):.3f} <= 2^-79: {out <= F(1, 2**79)}")
    for k in (8, 7, 5):
        g = (1 - F(1, 2**79)) * (1 - F(91, 100000)) ** k
        print(f"g_{k} = {float(g):.12f}")


# ---------------------------------------------------------------- 5. Rice payload, 6. H_FS counts
def part_rice_hfs():
    print("\n## 5. Terminal Rice payload bound (l5.md Lemma T; golomb_rice.rs at HEAD)")
    capT = 1135350370
    r = isqrt(capT)
    cs = r if r * r == capT else r + 1
    bits = 16384 * 9 + (2 * 128 * cs) // 256
    print(f"coordinate cost 9 + floor(zigzag/256), zigzag <= 2|v|; sum|z| <= 128 sqrt(S_T); payload <= {bits:,} bits = {-(-bits // 8):,} bytes <= 24,576: {bits <= 196608}")
    print(f"largest cap with the bound under 196,608 bits: S_T <= {((196608 - 16384 * 9) * 256 // 256) ** 2:,} (= 49,152^2 = {49152**2:,})")
    print("\n## 6. Honest H_FS query counts (soundness-fprime/qmax.py formula, recomputed)")
    per_phase_search = 1 + 6 * 4096 + 498
    pow_q = 256 * per_phase_search * 2 ** (12 + 7)
    blocks = {"L0": 1024, "L1": 110, "L2": 30, "L3": 12, "L4": 8, "L5": 7, "T": 5}
    chal = 2 * blocks["L0"] + 4096 * sum(2 * blocks[k] for k in ("L1", "L2", "L3", "L4", "L5", "T"))
    argued = pow_q + 256 * chal + 256 * 2**16
    code = pow_q + 256 * chal + 256 * 2**32
    print(f"searches {256 * per_phase_search:,}; PoW probes at most 2^19 each (largest target 12 bits, proofsize.log)")
    print(f"H(256) argued = 2^{math.log2(argued):.4f}; code-only E_plan bound = 2^{math.log2(code):.4f}")


def main():
    part_rho2()
    part_encoding()
    part_gk()
    part_rice_hfs()


if __name__ == "__main__":
    main()
