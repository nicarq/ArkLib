"""Full-size numbers for eqweights.md (computational certificate).

Everything here is exact integer or rational arithmetic, except the final log2 values, which are
floating point and are only printed.  The script computes, for every full row r = 66..92 of the
identity root (one group is a pair (r, j); the numbers do not depend on j):

  * the block weights p_L of the centred range of F_q in balanced base 8 (Lemma 1),
  * the Fourier mass at zero W(0) of the word majorant and the conditional atoms theta_i (Lemma 5),
  * for each of the eight h-variables and each admissible ratio c, the exact dimension over F_q of
    the space V_c of frequency vectors whose table has two proportional halves (section 6.2),
  * the bound  E Gamma <= 110/Q + (Q-1) W(0) + 12 W(Red)  of Theorem 1.
"""
from fractions import Fraction as Fr
from functools import cache
from math import comb, factorial, log2
import numpy as np

q = 2**32 - 99
Q = q**4
W0 = Fr(101, 108)            # constant Fourier coefficient of G(s) = 1 - (7/54) sin^2(pi s)
LEVELS, USED = 11, 10        # digits per word; levels 0..9 carry the nine differences


def block_weights():
    lo, hi = -(q - 1) // 2, (q - 1) // 2
    assert -4 * (8**LEVELS - 1) // 7 <= lo and hi <= 3 * (8**LEVELS - 1) // 7
    n = [0] * (LEVELS + 1)

    def visit(level, top):
        a, b = top - 4 * (8**level - 1) // 7, top + 3 * (8**level - 1) // 7
        if b < lo or a > hi:
            return
        if lo <= a and b <= hi:
            n[level] += 1
            return
        for d in range(-4, 4):
            visit(level - 1, top + d * 8**(level - 1))

    visit(LEVELS, 0)
    assert sum(c * 8**L for L, c in enumerate(n)) == q
    return n, [Fr(c * 8**L, q) for L, c in enumerate(n)]


def word_measure(p):
    """pi[J] = weight of the component with J active differences, J = 0..9 (J = max(L-1, 0), capped)."""
    pi = [Fr(0)] * USED
    for L, w in enumerate(p):
        pi[min(max(L - 1, 0), USED - 1)] += w
    zero_mass = sum(pi[J] * W0**J for J in range(USED))
    theta = []
    for i in range(USED - 1):
        A = sum(pi[J] for J in range(i + 1))
        B = sum(pi[J] * W0**(J - i - 1) for J in range(i + 1, USED))
        theta.append((A + W0 * B) / (A + B))
    return pi, zero_mass, theta


def rank_mod_q(M):
    M = np.array(M, dtype=np.int64) % q
    M = M.astype(np.uint64)
    qq = np.uint64(q)
    rank = 0
    for col in range(M.shape[1]):
        rows = np.nonzero(M[rank:, col])[0]
        if rows.size == 0:
            continue
        piv = rank + int(rows[0])
        if piv != rank:
            M[[rank, piv]] = M[[piv, rank]]
        inv = np.uint64(pow(int(M[rank, col]), q - 2, q))
        M[rank] = (M[rank] * inv) % qq
        f = M[:, col].copy()
        f[rank] = 0
        nz = np.nonzero(f)[0]
        if nz.size:
            M[nz] = (M[nz] + qq - (f[nz, None] * M[rank][None, :]) % qq) % qq
        rank += 1
        if rank == M.shape[0]:
            break
    return rank


def layout(r):
    """Per slice of fixed i: for h in 0..255 the pair (word index, level) if the slot carries a used level."""
    n0 = 256 * r - 16768
    first, last = -(-n0 // 11), (n0 + 256) // 11 - 1
    slot = {}
    for w, b in enumerate(range(first, last + 1)):
        for l in range(USED):
            slot[11 * b + l - n0] = (w, l)
    assert last < 640
    return last - first + 1, slot


def table_row(slot, h, n1):
    """Coefficients of lambda(h) in the unknowns nu: lambda_l = nu_{l-1} - 8 nu_l."""
    row = [0] * n1
    if h in slot:
        w, l = slot[h]
        if l >= 1:
            row[9 * w + l - 1] += 1
        if l <= 8:
            row[9 * w + l] -= 8
    return row


VALUES = (1, 7, 8, 9)
RATIOS = sorted({Fr(s * a, b) for a in VALUES for b in VALUES for s in (1, -1)} | {Fr(0)})


def worst_dimension(r, t):
    """max over admissible ratios (a : b), including (1 : 0), of dim {nu : b*lambda(h + 2^t) = a*lambda(h)}."""
    words, slot = layout(r)
    n1 = 9 * words
    lows = [h for h in range(256) if not (h >> t) & 1]
    rows0 = [table_row(slot, h, n1) for h in lows]
    rows1 = [table_row(slot, h | (1 << t), n1) for h in lows]
    R0, R1 = np.array(rows0, dtype=np.int64), np.array(rows1, dtype=np.int64)
    best = n1 - rank_mod_q(R0)                       # ratio infinity: the lower half vanishes
    for c in RATIOS:
        best = max(best, n1 - rank_mod_q(c.denominator * R1 - c.numerator * R0))
    return n1, best


def log2_fraction(x):
    return log2(x.numerator) - log2(x.denominator)


@cache
def power_upper(x, n):
    """Round x^n upward to a multiple of 2^-384 before combining the section 6 terms."""
    scale = 2**384
    return Fr(-(-(scale * x**n) // 1), scale)


def theta_product(theta, words, forced):
    """Upper bound on the product of the largest forced conditional atoms."""
    assert forced >= 0
    total, left = Fr(1), forced
    for v in sorted(theta, reverse=True):
        take = min(left, 16 * words)
        total *= power_upper(v, take)
        left -= take
    assert left == 0
    return total


def main():
    n, p = block_weights()
    print("q =", q, " Q = q^4, log2 Q = %.6f" % (4 * log2(q)))
    print("blocks of size 8^L in the centred range, L = 0..11:", n)
    print("p_L:", ["%.3e" % float(x) for x in p])
    pi, zero_mass, theta = word_measure(p)
    print("word majorant: mass at zero = %.6f = 2^%.4f" % (float(zero_mass), log2_fraction(zero_mass)))
    print("conditional atoms theta_0..theta_8:", ["%.5f" % float(v) for v in theta])
    print("admissible ratios for an h-variable:", len(RATIOS), "finite and one infinite")
    print()
    print("row words  n     main=(Q-1)W(0)   worst dim V_c (16 slices)   12*W(Red)    110/Q      total   2^41*total")
    worst_total = Fr(0)
    for r in range(66, 93):
        words, _ = layout(r)
        nfree = 16 * 9 * words
        main = (Q - 1) * power_upper(zero_mass, 16 * words)
        # one variable against the rest: the four i-variables
        red = 4 * 4 * theta_product(theta, words, nfree // 2)
        dims = []
        for t in range(8):
            n1, d1 = worst_dimension(r, t)
            dims.append(16 * d1)
            red += (len(RATIOS) + 1) * theta_product(theta, words, nfree - 16 * d1)
        # a variables against 12 - a, a >= 2: Segre cone of dimension 2^a + 2^b - 1
        for a in range(2, 7):
            b = 12 - a
            splits = comb(12, a) if a < 6 else comb(12, 6) // 2
            dim = 2**a + 2**b - 1
            degree = comb(2**a + 2**b - 2, 2**a - 1)
            red += splits * degree * theta_product(theta, words, nfree - dim)
        red *= 12
        irr = Fr(110, Q)
        total = main + red + irr
        assert main**10 <= Fr(1, 2**1682)
        assert (main + red)**10 <= Fr(1, 2**1307)
        assert total**100 <= Fr(1, 2**12121)
        if r in (74, 85):
            assert red**10 <= Fr(1, 2**1395)
        worst_total = max(worst_total, total)
        print("%3d %5d %5d   2^%9.2f     %-26s 2^%8.2f  2^%7.3f  2^%8.4f  2^%8.4f"
              % (r, 16 * words, nfree, log2_fraction(main), max(dims), log2_fraction(red),
                 log2_fraction(irr), log2_fraction(total), 41 + log2_fraction(total)))
    print()
    worst_log = log2_fraction(worst_total)
    print("largest total over the 27 full rows: 2^%.4f; times 2^41: 2^%.4f" % (worst_log, 41 + worst_log))
    groups = 27 * 128
    e_minus_one = sum(Fr(1, factorial(i)) for i in range(1, 8)) + Fr(9, 8 * factorial(8))
    combined = e_minus_one * groups * 2**41 * worst_total
    assert combined**100 <= Fr(1, 2**6768)
    print("all %d full groups, with the factor e-1 of section 7: 2^%.3f"
          % (groups, log2_fraction(combined)))
    print("Rational upper bounds checked: per group 2^-80.21, all full groups 2^-67.68.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    main()
