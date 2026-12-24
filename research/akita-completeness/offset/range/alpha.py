#!/usr/bin/env python3
"""Exact moments of X = |c(w)|^2 on the d=128, weight-31 signed shell, checked against the archive's
inner-mass certificate (alpha >= 1 - 64 q1*, a union over the 64 frequency pairs).

Usage: python3 alpha.py MMAX CERT_JSON
Moments. With f_i = cosh(x w^i + y w^-i), E_eps over signs of a support S is prod_{i in S} f_i,
and E_shell = e_31(f)/C(128,31). Each power sum p_k = sum_i f_i^k contains only (xy)^a terms for
a < 128 (sum_i w^{i(a-b)} = 0 unless a = b), so Newton's identities run in Z[[z]], z = xy, and
E X^m = (m!)^2 [z^m] e_31 / C(128,31). In the basis z^a/(a!)^2 a product is sum C(c,a)^2 A_a B_b.
"""
import json
import sys
from fractions import Fraction as F
from math import comb, factorial

D, WT = 128, 31


def mu(k, n):
    return sum(comb(k, j) * (2 * j - k) ** n for j in range(k + 1)) // 2**k


def mul(A, B, M):
    out = [0] * (M + 1)
    for a, x in enumerate(A):
        if x:
            for b in range(M + 1 - a):
                if B[b]:
                    out[a + b] += comb(a + b, a) ** 2 * x * B[b]
    return out


def moments(M):
    p = [None] + [[D * mu(k, 2 * a) for a in range(M + 1)] for k in range(1, WT + 1)]
    E = [[1] + [0] * M]  # E[k] = k! e_k, integer coefficients in the normalized basis
    for k in range(1, WT + 1):
        acc = [0] * (M + 1)
        for i in range(1, k + 1):
            term = mul(E[k - i], p[i], M)
            c = (-1) ** (i - 1) * factorial(k - 1) // factorial(k - i)
            acc = [s + c * t for s, t in zip(acc, term)]
        E.append(acc)
    denom = factorial(WT) * comb(D, WT)
    return [F(E[WT][m], denom) for m in range(M + 1)]


def main():
    M = int(sys.argv[1])
    cert = json.load(open(sys.argv[2]))
    mom = moments(M)
    cm = cert["moments_M0_to_M30"]
    agree = all(mom[m] == F(cm[str(m)]) for m in range(min(M, 30) + 1))
    print(f"exact moments E X^m, m <= {M}; equal to the certificate's M0..M30: {agree}")
    print(f"E X = {mom[1]}, E X^2 = {mom[2]} (complex Gaussian would give 31 and 1922)")
    t = F(cert["fixed_point_containment"]["certified_tail_start_sq"])
    print(f"tail start t = {float(t):.12f} (= (13 - 351/2^48)^2)")
    q1 = F(cert["claimed"]["q1_star"])
    print(f"certificate: per-frequency q1* = {float(q1):.6f}, alpha >= 1 - 64 q1* = {float(1 - 64 * q1):.5f}, p0 = {float(F(cert['claimed']['p0'])):.5f}")

if __name__ == "__main__":
    main()
