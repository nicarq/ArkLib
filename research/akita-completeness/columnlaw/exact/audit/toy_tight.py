"""Tight case: pivots plus identical copies only (no planes). The draft's m2, m3, m4 must then equal the exact moments."""
from fractions import Fraction as F
import numpy as np, toy
op = toy.op
for (B, J, c, n) in ((4, 2, 3, 3), (4, 3, 3, 3), (16, 2, 5, 2)):
    q, dtab = toy.digits_table(B, J, c)
    rng = np.random.default_rng(5)
    e = np.eye(n, dtype=np.int64)
    forms = [e[k] for k in range(n)] + [e[0], e[0], e[1]]
    s0 = rng.integers(0, q, size=len(forms)); s0[n] = s0[n+1] = s0[0]; s0[n+2] = s0[1]
    w = rng.integers(1, 3, size=len(forms))
    grids = np.meshgrid(*[np.arange(q, dtype=np.int64)]*n, indexing="ij")
    E = [(int(s0[i]) + sum(int(forms[i][k])*grids[k] for k in range(n))) % q for i in range(len(forms))]
    for j in range(J):
        d2 = dtab[j]**2; T = int(d2.sum()); gq = q*d2-T; mu = F(T, q)
        gm = lambda k, f=(lambda x: x): F(sum(f(F(int(v), q)**k) for v in gq), q)
        var, e3, a3, k4 = gm(2), gm(3), gm(3, abs), gm(4)
        op.Q = q; op.WEIGHT = [int(x) for x in w]; op.GMAX = F(10**6); op.PSI2 = F(10**6)
        op.digit = lambda jj: (mu, var, e3, a3, k4)
        op.covariance = lambda jj, lam: var if lam == 1 else None
        cl = op.classes({i: forms[i] for i in range(len(forms))}, s0)
        members = [m for _, m in cl]
        planes, circuits = op.structure([k for k, _ in cl])
        assert not planes and not circuits
        m2, m3, m4 = op.moments((members, planes, circuits), j)
        Dq = sum(int(w[i])*gq[E[i]] for i in range(len(forms)))
        vals, cnt = np.unique(Dq, return_counts=True)
        mom = [F(sum(int(v)**k*int(x) for v, x in zip(vals, cnt)), q**k*q**n) for k in range(5)]
        print(f"q={q} n={n} j={j}: ED2/m2 {float(mom[2]/m2):.9f}  |ED3|/m3 {float(abs(mom[3])/m3):.9f}  ED4/m4 {float(mom[4]/m4):.9f}  exact m2 equal: {mom[2] == m2}, exact m4 equal: {mom[4] == m4}")
