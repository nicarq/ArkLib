#!/usr/bin/env python3
"""Referee recomputation of the two largest terms of P in completeness.md (Lemmas 7.7, 7.9 to 7.11).

Independent of chain.py and budget.py: own digit laws (periodic counting), own enclosures.
Usage: python3 -I recompute.py > recompute.log
"""
from decimal import Decimal, getcontext
from fractions import Fraction as F
from math import isqrt, log2

getcontext().prec = 80
Q = 2**32 - 99
HALFQ = (Q - 1) // 2
CAP_L4, CAP_L5, CAP_T = 791546721, 5829133468, 1475955481
ZETA, X = 5006351261, 47536766
LOSS, POOL = F(91, 100000), F(1, 2**79)


def g(k):
    return (1 - POOL) * (1 - LOSS) ** k


def window(b, depth):
    reach = (b // 2 - 1) * (b**depth - 1) // (b - 1)
    return (-HALFQ, HALFQ) if reach >= HALFQ else (reach - Q + 1, reach)


def count_mod(lo, hi, P, s, w):
    """#{y in [lo,hi] : y mod P in [s, s+w)}."""
    def upto(Y):
        if Y < 0:
            return 0
        return (Y // P) * w + max(0, min(w, Y % P - s + 1))
    shift = (-lo // P + 1) * P
    return upto(hi + shift) - upto(lo - 1 + shift)


def digit_laws(b, depth):
    lo, hi = window(b, depth)
    h, laws = b // 2, []
    for k in range(depth):
        ck = h * (b**k - 1) // (b - 1)
        law = {}
        if k < depth - 1:
            for v in range(-h, h):
                n = count_mod(lo + ck, hi + ck, b ** (k + 1), (v % b) * b**k, b**k)
                if n:
                    law[v] = n
        else:
            bk = b**k
            for t in range((lo + ck) // bk, (hi + ck) // bk + 1):
                n = min(hi + ck, (t + 1) * bk - 1) - max(lo + ck, t * bk) + 1
                if n > 0:
                    law[t] = n
        assert sum(law.values()) == hi - lo + 1
        laws.append(law)
    return laws


def moments(law):
    n = sum(law.values())
    return F(sum(v * v * c for v, c in law.items()), n), F(sum(v**4 * c for v, c in law.items()), n)


def sqrt_up(x):
    x = F(x)
    s = F(isqrt(x.numerator * 10**30 // x.denominator) + 1, 10**15)
    assert s * s >= x
    return s


def exp_neg_up(a):
    """Upper enclosure of exp(-a), a >= 0 rational."""
    a = Decimal(a.numerator) / Decimal(a.denominator)
    return F((-a).exp()) * (1 + F(1, 10**60))


def main():
    e2u64 = F(sum(v * v for v in range(-32, 32)), 64)
    e4u64 = F(sum(v**4 for v in range(-32, 32)), 64)
    v2 = e4u64 - e2u64**2
    assert e2u64 == F(4098, 12)
    laws64 = digit_laws(64, 6)
    mom = [moments(l) for l in laws64]
    max_e2 = max(m2 for m2, _ in mom)
    sd_sum = sum(sqrt_up(m4 - m2 * m2) for m2, m4 in mom)
    print("base-64 depth-6 field digits: E d^2 per digit", [f"{float(m2):.7f}" for m2, _ in mom])
    print("  max E d^2 =", float(max_e2), "; top-digit values", sorted(laws64[-1]))
    for b, dpt in ((32, 7), (16, 8)):
        ms = [moments(l)[0] for l in digit_laws(b, dpt)]
        print(f"base-{b} depth-{dpt}: max E d^2 = {float(max(ms)):.9f} (uniform digit {float(F(b*b+2,12))})")

    low5 = 2 * 32768 * e2u64
    top5 = 2 * F(CAP_L4, 4096) + 2 * F(32768, 4)
    field5 = 2 * 64 * 128 * 6 * max_e2
    mu5 = low5 + top5 + field5
    r5 = 1 - g(7) + 31 * mu5 / ZETA
    print(f"\nLemma 7.7: mu_5 = {float(low5):,.1f} + {float(top5):,.1f} + {float(field5):,.1f} = {float(mu5):,.2f}")
    print(f"1 - g7 = {float(1 - g(7)):.9f}; 31 mu_5 / zeta = {float(31 * mu5 / ZETA):.9f}; sum = {float(r5):.9f}")

    fixed = 2 * 16384 * e2u64 + 2 * F(16384, 4) + 2 * 63 * 128 * 6 * max_e2
    mstar = fixed + F(2 * ZETA, 4096)
    rz = sqrt_up(ZETA)
    V = (256 * (sqrt_up(v2) + F(1, 2)) + 2 * rz / 64) ** 2 + 8064 * 4 * sd_sum**2
    maxd2 = sum(max(v * v for v in l) for l in laws64)
    M = max(F(2 * maxd2), 2048 + 2 * (2 * rz / 64 + 1))
    t = X - mstar
    assert 0 < t and X <= CAP_T // 31
    cant = V / (V + t * t)
    bern = exp_neg_up(t * t / (2 * (V + M * t / 3)))
    retry = exp_neg_up(4096 * g(5) * (1 - F(31 * X, CAP_T)))
    rhoT = min(cant, bern) + retry
    print(f"\nLemma 7.9: fixed part {float(fixed):,.2f}; m* = {float(mstar):,.2f}; V = {float(V):,.0f}; M = {float(M):,.1f}")
    print(f"Lemma 7.10: x - m* = {float(t):,.1f}; Cantelli {float(cant):.6e}; Bernstein {float(bern):.6e}; retry {float(retry):.6e}")
    print(f"rho_T' = {float(rhoT):.9f}")
    print(f"\n(1-g7+31mu5/zeta) + rho_T' = {float(r5 + rhoT):.9f}  (chain.log: 0.355305679 + 0.016202960)")

    rho0, rho1 = F(32792826, 10**10), F(15, 10**10)
    rho2, eps_enc = F(1712285877, 2 * 10**11), F(188211, 10**9)
    P = rho0 + rho1 + rho2 + (1 - g(8)) + eps_enc + r5 + rhoT + F(94, Q**4) + F(1, 2**141)
    print(f"P with chain.log's rho_2 and eps_enc = {float(P):.9f}; 1-g8 = {float(1 - g(8)):.9f}")
    allow = 2 ** (-128 / 4096) - float(P)
    print(f"allowance = {allow:.6f}; (P + 0.58777)^4096 = 2^{4096 * log2(float(P) + 0.58777):.3f}")

    print("\nLemma 7.8 at cap_T:", "payload bits <=", 16384 * 9 + isqrt(CAP_T) + 1, "of", 24576 * 8)

    print("\nSensitivity of the terminal term to the fixed part (energy units added to m*):")
    for extra in (0, 50_000, 100_000, 200_000, 400_000):
        tt = t - extra
        b2 = exp_neg_up(tt * tt / (2 * (V + M * tt / 3))) if tt > 0 else F(1)
        print(f"  +{extra:>7,}: rho_T' = {float(min(V / (V + tt * tt), b2) + retry):.5f}")


if __name__ == "__main__":
    main()
