"""Certificate data for Section 6 of Filter.lean (alpha >= 12/25).

Reads the published degree-30 dual of the archive (refs/cert_d128_w31_gamma13.json), converts it
to the power basis in x = |c(omega)|^2, finds the subdivisions on which the homogeneous
(Bernstein) coefficients are nonnegative, and computes the moment table by the Newton recurrence.
Everything printed here is rechecked by the Lean kernel; this script is not trusted.

usage: python3 -I gen_alpha.py <archive dir> [--lean]
"""
import json
import sys
from fractions import Fraction as F
from math import comb, factorial, lcm, log2
from pathlib import Path

D_, W_, KMAX = 128, 31, 30


def cheb_to_power(coeff, width):
    previous, current = [F(1)], [F(-1), F(2, width)]
    poly = [F(0)] * len(coeff)
    poly[0] = coeff[0]
    for r in coeff[1:]:
        following = [F(0)] * (len(current) + 1)
        for k, c in enumerate(current):
            poly[k] += c * r
            following[k] -= 2 * c
            following[k + 1] += F(4, width) * c
        for k, c in enumerate(previous):
            following[k] -= c
        previous, current = current, following
    return poly


def form(p, a, b, D):
    """Coefficients g_i of sum_k p_k (a u + b t)^k (D t + D u)^(n-k) = sum_i g_i t^i u^(n-i)."""
    def mul_lin(g, bt, au):
        return [bt * x + au * y for x, y in zip([0] + g, g + [0])]
    out = []
    powers = [1]
    for c in reversed(p):
        out = mul_lin(out, b, a) if out else []
        out = [x + c * y for x, y in zip(out, powers)] if out else [c * y for y in powers]
        powers = mul_lin(powers, D, D)
    return out


def cover(p, lo, hi, D):
    """Dyadic breakpoints (numerators over D * 2^depth) on which form() is nonnegative."""
    leaves = []

    def split(a, b, depth):
        if min(form(p, a, b, D << depth)) >= 0:
            leaves.append((F(a, D << depth), F(b, D << depth)))
            return
        assert depth < 40
        split(2 * a, a + b, depth + 1)
        split(a + b, 2 * b, depth + 1)
    split(lo, hi, 0)
    den = lcm(*(x.denominator for leaf in leaves for x in leaf))
    points = [int(leaves[0][0] * den)] + [int(b * den) for _, b in leaves]
    assert all(x < y for x, y in zip(points, points[1:]))
    for a, b in zip(points, points[1:]):
        assert min(form(p, a, b, den)) >= 0
    return den, points


def sigma(i, l):
    return sum(comb(i, j) * (2 * j - i) ** l for j in range(i + 1))


def table(d, w, kmax):
    """T[s][k] = sum over signed s-subsets c of (sum_i c_i 2cos(pi i/d))^(2k)."""
    T = [[1] + [0] * kmax]
    for s in range(1, w + 1):
        row = []
        for k in range(kmax + 1):
            acc = 0
            for i in range(1, s + 1):
                inner = sum(comb(2 * k, 2 * l) * sigma(i, 2 * l) * comb(2 * l, l) * T[s - i][k - l]
                            for l in range(k + 1))
                acc += (-1) ** (i + 1) * inner
            assert d * acc % s == 0
            row.append(d * acc // s)
        T.append(row)
    return T


def main():
    archive = Path(sys.argv[1])
    cert = json.loads((archive / "refs" / "cert_d128_w31_gamma13.json").read_text())
    dual = cert["dual_poly"]["coeffs_r0_to_r30"]
    power = cheb_to_power([F(dual[str(i)]) for i in range(31)], 961)
    qden = lcm(*(c.denominator for c in power))
    qint = [int(c * qden) for c in power]
    tail = F(cert["fixed_point_containment"]["certified_tail_start_sq"])
    assert tail == (13 - F(351, 2**48)) ** 2 and tail.denominator == 2**96

    den0, pts0 = cover(qint, 0, 961, 1)
    qint1 = [qint[0] - qden] + qint[1:]
    den1, pts1 = cover(qint1, tail.numerator, 961 * 2**96, 2**96)

    T = table(D_, W_, KMAX)
    shell = comb(D_, W_) * 2**W_
    mom = []
    for k in range(KMAX + 1):
        assert T[W_][k] % comb(2 * k, k) == 0
        mom.append(T[W_][k] // comb(2 * k, k))
        assert F(mom[k], shell) == F(cert["moments_M0_to_M30"][str(k)])
    mass = sum(F(q, qden) * F(m, shell) for q, m in zip(qint, mom))
    assert mass == F(cert["claimed"]["q1_star"])
    lower = 1 - 64 * mass
    assert lower == F(cert["claimed"]["p0"]) and lower > F(12, 25)
    lhs = 64 * sum(q * m for q, m in zip(qint, mom))
    assert 25 * lhs <= 13 * qden * shell
    info = dict(qden_bits=qden.bit_length(), leaves0=len(pts0) - 1, den0=den0,
                leaves1=len(pts1) - 1, den1_log2=log2(den1), alpha=float(lower),
                table_bits=max(x.bit_length() for r in T for x in r))
    print(json.dumps(info), file=sys.stderr)
    if "--lean" in sys.argv:
        def lst(xs):
            return "[" + ", ".join(str(x) for x in xs) + "]"
        print("def dualPos : List ℕ :=\n  " + lst([max(q, 0) for q in qint]) + "\n")
        print("def dualNeg : List ℕ :=\n  " + lst([max(-q, 0) for q in qint]) + "\n")
        print("def dualDen : ℕ := " + str(qden) + "\n")
        print("def cover0Den : ℕ := " + str(den0) + "\n")
        print("def cover0 : List ℕ :=\n  " + lst(pts0) + "\n")
        print("def cover1Den : ℕ := " + str(den1) + "\n")
        print("def cover1 : List ℕ :=\n  " + lst(pts1) + "\n")
        fac = factorial(2 * KMAX)
        A = [[x * fac // factorial(2 * k) for k, x in enumerate(r)] for r in T]
        B = [[sigma(j, 2 * l) * D_ * comb(2 * l, l) * fac // factorial(2 * l)
              for l in range(KMAX + 1)] for j in range(W_ + 1)]
        assert all(x * factorial(2 * k) == y * fac for r, t in zip(A, T)
                   for k, (x, y) in enumerate(zip(r, t)))
        print("def tailNum : ℕ := " + str(tail.numerator) + "\n")
        print("def cover1Lo : ℕ := " + str(pts1[0]) + "\n")
        print("def moments : List ℕ :=\n  " + lst(mom) + "\n")
        print("def esTable : List (List ℕ) :=\n  [" + ",\n   ".join(lst(r) for r in A) + "]\n")
        print("def psTable : List (List ℕ) :=\n  [" + ",\n   ".join(lst(r) for r in B) + "]\n")

main()
