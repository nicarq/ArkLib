"""Exhaustive check of the Poisson identity and of its average over the point (eqweights.md, section 3).

For a small prime p, K = F_{p^d}, m variables and n linear forms tau(a c_j(rho)), where c_j is the
multilinear extension of a table with entries in F_p, and for functions G_j on F_p with nonnegative
Fourier coefficients and G_j(0) = 1, the script checks for EVERY point rho of K^m that
    sum_{a != 0} prod_j G_j(tau(a c_j(rho)))  =  Q * W{nu : P_nu(rho) = 0} - 1,
then that the average over rho equals  sum_nu W(nu) (Q Pr[P_nu = 0] - 1), and, for every table that
occurs, the splitting identity  Q Pr[P = 0] - 1 = Q Pr[P_0 = P_1 = 0] - Pr[P_0 = P_1].
"""
import itertools
import numpy as np
from gf import Field


def run(p, d, m, n, seed, mixture=False):
    rng = np.random.default_rng(seed)
    F = Field(p, d)
    Q = F.Q
    pts, w = F.eq_weights(m)
    tables = rng.integers(0, p, size=(n, 2**m))
    tables[0] = 0; tables[0, 1] = 1; tables[0, 0] = (-8) % p        # the shape used in the note: e_{S'} - 8 e_S
    ghat = rng.random((n, p)); ghat[:, 0] += 1.0
    ghat = ghat + ghat[:, (-np.arange(p)) % p]
    ghat /= ghat.sum(axis=1, keepdims=True)
    char = np.cos(2 * np.pi * np.outer(np.arange(p), np.arange(p)) / p)
    Gval = ghat @ char                                              # Gval[j, t] = G_j(t)
    assert np.all(Gval[:, 0] > 1 - 1e-12)
    forms = np.array([F.combine(t, w) for t in tables])             # forms[j, rho] = c_j(rho) in K
    nus = np.array(list(itertools.product(range(p), repeat=n)))
    weight = np.prod(ghat[np.arange(n)[None, :], nus], axis=1)
    if mixture:                                                     # word majorant: a mixture that switches forms off
        eps = 0.3
        off = np.prod(ghat[np.arange(n - 1)[None, :], nus[:, :-1]], axis=1) * (nus[:, -1] == 0)
        weight = (1 - eps) * weight + eps * off
    assert abs(weight.sum() - 1) < 1e-12
    lam = (nus @ tables) % p                                        # table of P_nu
    zero = np.array([F.combine(t, w) == 0 for t in lam])            # zero[nu, rho]
    worst = 0.0
    lhs_all = np.zeros(len(pts))
    for a in range(1, Q):
        prod = np.ones(len(pts))
        vals = [Gval[j][F.tau[F.mul[a, forms[j]]]] for j in range(n)]
        if mixture:
            head = np.prod(vals[:-1], axis=0)
            prod = (1 - eps) * head * vals[-1] + eps * head
        else:
            prod = np.prod(vals, axis=0)
        lhs_all += prod
    rhs_all = Q * (weight[:, None] * zero).sum(axis=0) - 1
    worst = np.abs(lhs_all - rhs_all).max()
    assert worst < 1e-9, worst
    prob = zero.mean(axis=1)
    avg_formula = float((weight * (Q * prob - 1)).sum())
    assert abs(lhs_all.mean() - avg_formula) < 1e-9
    w0n = weight[0]
    assert abs(avg_formula - ((Q - 1) * w0n + (weight[1:] * (Q * prob[1:] - 1)).sum())) < 1e-9
    # splitting on the last variable: P = (1 - x) P_0 + x P_1
    half = 2 ** (m - 1)
    pts1, w1 = F.eq_weights(m - 1)
    split_worst = 0.0
    for t, pr in zip(lam, prob):
        v0, v1 = F.combine(t[:half], w1), F.combine(t[half:], w1)
        both, equal = np.mean((v0 == 0) & (v1 == 0)), np.mean(v0 == v1)
        split_worst = max(split_worst, abs((Q * pr - 1) - (Q * both - equal)))
    assert split_worst < 1e-9
    print(f"p={p} d={d} Q={Q} m={m} n={n} mixture={mixture}: {len(pts)} points, {len(nus)} frequencies; "
          f"largest |lhs - rhs| over points {worst:.1e}; E Gamma = {lhs_all.mean():.6f} = formula {avg_formula:.6f}; "
          f"(Q-1)W(0) = {(Q-1)*w0n:.6f}; splitting identity error {split_worst:.1e}")


if __name__ == "__main__":
    run(3, 1, 2, 4, 1)
    run(5, 1, 2, 4, 2)
    run(7, 1, 2, 3, 3)
    run(3, 2, 2, 4, 4)
    run(5, 1, 3, 4, 5)
    run(3, 2, 3, 4, 6)
    run(5, 2, 2, 3, 7)
    run(7, 2, 2, 3, 8)
    run(3, 1, 4, 5, 9)
    run(3, 2, 4, 4, 10)
    run(5, 1, 3, 4, 11, mixture=True)
    run(3, 2, 3, 4, 12, mixture=True)
