"""Exhaustive check of the zero counts of multilinear polynomials (eqweights.md, section 4).

For small p, d, m the script enumerates EVERY table lambda in F_p^(2^m), counts the zeros of its
multilinear extension P over K^m with K = F_{p^d}, factors P, and asserts
  * P irreducible and depending on exactly m' variables:
        -(m'-1)/Q  <=  Q Pr[P = 0] - 1  <=  (m'-1)(m'-2)/Q                         (Lemma 3)
  * P nonzero with irreducible factors in m_1, ..., m_k variables:
        Pr[P = 0]  <=  sum_i (1/Q + (m_i-1)(m_i-2)/Q^2)
  * for every pair f, g without common factor:  Pr[f = g = 0] <= m(m-1)/Q^2      (Lemma 2a)
"""
import itertools
from fractions import Fraction as Fr
import numpy as np
from gf import Field


def zero_matrix(F, m, tables):
    """Boolean matrix [table, point]: the extension of the table vanishes at the point."""
    _, w = F.eq_weights(m)
    ok = np.ones((len(tables), w.shape[0]), dtype=bool)
    for i in range(F.d):
        ok &= ((tables @ F.coef[w][:, :, i].T) % F.p) == 0
    return ok


def factor(table, variables, p):
    """Irreducible factors of a nonzero multilinear polynomial given by its table: list of (variables, table)."""
    table = np.asarray(table) % p
    m = len(variables)
    idx = np.arange(2**m)
    live = [i for i in range(m) if np.any(table[idx | (1 << i)] != table[idx & ~(1 << i)])]
    if len(live) < m:                                   # drop the variables P does not depend on
        keep = [s for s in range(2**m) if all(not (s >> i) & 1 for i in range(m) if i not in live)]
        return factor(table[keep], [variables[i] for i in live], p)
    if m == 0:
        return []
    for size in range(0, m - 1):                        # every split {0} + rest | complement
        for rest in itertools.combinations(range(1, m), size):
            A = [0, *rest]
            B = [i for i in range(m) if i not in A]
            mat = np.zeros((2**len(A), 2**len(B)), dtype=np.int64)
            for s in range(2**m):
                a = sum(((s >> v) & 1) << k for k, v in enumerate(A))
                b = sum(((s >> v) & 1) << k for k, v in enumerate(B))
                mat[a, b] = table[s]
            i0, j0 = np.argwhere(mat)[0]
            if np.all((mat * mat[i0, j0] - np.outer(mat[:, j0], mat[i0, :])) % p == 0):
                return (factor(mat[:, j0], [variables[v] for v in A], p)
                        + factor(mat[i0, :], [variables[v] for v in B], p))
    lead = int(table[np.nonzero(table)[0][0]])
    return [(tuple(variables), tuple(int(x) for x in (table * pow(lead, p - 2, p)) % p))]


def run(p, d, m, pairs=False):
    F = Field(p, d)
    Q = F.Q
    tables = np.array(list(itertools.product(range(p), repeat=2**m)), dtype=np.int64)
    Z = zero_matrix(F, m, tables)
    count = Z.sum(axis=1)
    points = Q**m
    stats, extreme, factors = {}, {}, []
    for t, N in zip(tables, count):
        if not t.any():
            assert N == points
            factors.append(None)
            continue
        fs = factor(t, list(range(m)), p)
        factors.append(frozenset(fs))
        k = len(fs)
        stats[k] = stats.get(k, 0) + 1
        prob = Fr(int(N), points)
        assert prob <= sum(Fr(1, Q) + Fr((len(v) - 1) * (len(v) - 2), Q * Q) for v, _ in fs)
        if k == 0:
            assert N == 0
        if k == 1:
            mm = len(fs[0][0])
            x = Q * prob - 1
            assert Fr(-(mm - 1), Q) <= x <= Fr((mm - 1) * (mm - 2), Q)
            lo, hi = extreme.get(mm, (0, 0))
            extreme[mm] = (min(lo, x * Q), max(hi, x * Q))
    line = (f"p={p} d={d} Q={Q} m={m}: {len(tables)} tables; number with k irreducible factors: "
            f"{dict(sorted(stats.items()))}; for irreducible P in m' variables, range of Q(Q Pr[P=0] - 1): "
            + ", ".join(f"m'={mm}: [{float(lo):.3f}, {float(hi):.3f}] (allowed [{-(mm-1)}, {(mm-1)*(mm-2)}])"
                        for mm, (lo, hi) in sorted(extreme.items())))
    if pairs:
        joint = Z.astype(np.int64) @ Z.astype(np.int64).T
        worst, checked = Fr(0), 0
        for i in range(1, len(tables)):
            for j in range(i + 1, len(tables)):
                if factors[i] & factors[j]:
                    continue
                checked += 1
                worst = max(worst, Fr(int(joint[i, j]), points))
        assert worst <= Fr(m * (m - 1), Q * Q)
        line += f"; {checked} coprime pairs, largest Q^2 Pr[f=g=0] = {float(worst*Q*Q):.3f} (allowed {m*(m-1)})"
    print(line, flush=True)


if __name__ == "__main__":
    run(3, 1, 2, pairs=True)
    run(5, 1, 2, pairs=True)
    run(3, 2, 2, pairs=True)
    run(7, 2, 2)
    run(2, 2, 3, pairs=True)
    run(2, 3, 3, pairs=True)
    run(3, 1, 3)
    run(3, 2, 3)
    run(5, 1, 3)
    run(2, 2, 4)
    run(2, 3, 4)
