"""Exhaustive small checks of Lemma 5 of eqweights.md (anticoncentration on a variety).

A measure on F_p^n whose coordinate i, given the coordinates after it, has largest atom theta_i
gives a closed set of dimension D and degree delta at most
    delta * (product of the n - D largest theta_i).
Checked here for the matrices of rank at most 1 (dimension r + c - 1, degree C(r + c - 2, r - 1)),
read through a random injective linear map, for product measures and for a mixture of the kind
used by the word majorant.
"""
import itertools
from math import comb
import numpy as np


def rank_at_most_one(mats, p):
    r, c = mats.shape[1:]
    ok = np.ones(len(mats), dtype=bool)
    for i, j in itertools.combinations(range(r), 2):
        for k, l in itertools.combinations(range(c), 2):
            ok &= (mats[:, i, k] * mats[:, j, l] - mats[:, i, l] * mats[:, j, k]) % p == 0
    return ok


def run(p, r, c, n, mixture, seed):
    rng = np.random.default_rng(seed)
    pts = np.array(list(itertools.product(range(p), repeat=n)), dtype=np.int64)
    while True:                                           # injective linear map F_p^n -> F_p^(r*c)
        L = rng.integers(0, p, size=(r * c, n))
        if len({tuple(v) for v in (pts @ L.T) % p}) == len(pts):
            break
    inside = rank_at_most_one(((pts @ L.T) % p).reshape(-1, r, c), p)
    atoms = rng.dirichlet(np.ones(p) * 0.4, size=n)
    atoms[:, 0] += 1.5; atoms /= atoms.sum(axis=1, keepdims=True)
    weight = np.prod(atoms[np.arange(n)[None, :], pts], axis=1)
    theta = atoms.max(axis=1)
    if mixture:                                           # with probability eps the last two coordinates are zero
        eps = 0.25
        off = np.prod(atoms[np.arange(n - 2)[None, :], pts[:, :-2]], axis=1) * np.all(pts[:, -2:] == 0, axis=1)
        weight = (1 - eps) * weight + eps * off
        theta = []
        for i in range(n):                                # largest atom of coordinate i given the later ones
            later = pts[:, i + 1:]
            keys = (later * (p ** np.arange(later.shape[1]))[None, :]).sum(axis=1) if i + 1 < n else np.zeros(len(pts), dtype=np.int64)
            num = np.zeros((p ** (n - i - 1), p))
            np.add.at(num, (keys, pts[:, i]), weight)
            theta.append(float((num / num.sum(axis=1, keepdims=True)).max()))
        theta = np.array(theta)
    assert abs(weight.sum() - 1) < 1e-12
    dim, deg = r + c - 1, comb(r + c - 2, r - 1)
    bound = deg * np.prod(np.sort(theta)[::-1][: max(n - dim, 0)])
    mass = weight[inside].sum()
    assert mass <= bound + 1e-12
    print(f"p={p} {r}x{c} rank<=1 through an injective map from F_p^{n}, mixture={mixture}: "
          f"mass {mass:.5f} <= degree {deg} * theta-product {bound/deg:.5f} = {bound:.5f}")


if __name__ == "__main__":
    for seed in range(3):
        run(5, 2, 2, 4, False, seed)
        run(3, 2, 3, 6, False, seed)
        run(5, 2, 3, 6, False, seed)
        run(3, 2, 4, 8, False, seed)
        run(3, 3, 3, 9, False, seed)
        run(3, 2, 4, 8, True, seed)
        run(5, 2, 3, 6, True, seed)
    for seed in range(3):                                 # lower-dimensional sections: n smaller than r*c
        run(5, 2, 3, 5, False, 10 + seed)
        run(3, 3, 3, 7, False, 10 + seed)
