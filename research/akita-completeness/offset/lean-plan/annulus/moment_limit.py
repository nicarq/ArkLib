"""How far the exact-moment method of Filter.lean can go on the annulus.

For the law of x = |c(zeta)|^2 over the signed shell (d = 128, w = 31) with exact moments
M_0..M_2m, the least value of E[p(x)^2] over polynomials p of degree <= m with p(169) = 1 is
1 / (v^T H^-1 v), H the Hankel matrix of the moments and v = (1, 169, ..., 169^m).  A dual
certificate Q = p^2 of degree 2m cannot give a band bound below this number, whatever the band
width.  Exact rational arithmetic.  Needed: beta <= 6.825e-6.
"""
from fractions import Fraction
from math import comb

def sigma(i, l):
    return sum(comb(i, j) * (2 * j - i) ** l for j in range(i + 1))

def table(d, w, kmax):
    sg = [[sigma(i, 2 * l) for l in range(kmax + 1)] for i in range(w + 1)]
    T = [[1] + [0] * kmax]
    for s in range(1, w + 1):
        row = []
        for k in range(kmax + 1):
            acc = 0
            for i in range(1, s + 1):
                inner = sum(comb(2 * k, 2 * l) * sg[i][l] * comb(2 * l, l) * T[s - i][k - l]
                            for l in range(k + 1))
                acc += (-1) ** (i + 1) * inner
            assert d * acc % s == 0
            row.append(d * acc // s)
        T.append(row)
    return T

def christoffel(M, m, x0):
    n = m + 1
    A = [[Fraction(M[i + j]) for j in range(n)] + [Fraction(x0) ** i] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]
        for r in range(c + 1, n):
            if A[r][c] != 0:
                f = A[r][c] / A[c][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    sol = [Fraction(0)] * n
    for r in range(n - 1, -1, -1):
        sol[r] = (A[r][n] - sum(A[r][j] * sol[j] for j in range(r + 1, n))) / A[r][r]
    return 1 / sum(Fraction(x0) ** i * sol[i] for i in range(n))

if __name__ == "__main__":
    d, w, kmax = 128, 31, 126
    T = table(d, w, kmax)
    card = comb(d, w) * 2 ** w
    M = [Fraction(T[w][k], comb(2 * k, k) * card) for k in range(kmax + 1)]
    assert M[0] == 1 and M[1] == 31
    for m in (15, 31, 55, 63):
        print(f"degree {2 * m}: least E[p^2] with p(169) = 1 is {float(christoffel(M, m, 169)):.4e}")
