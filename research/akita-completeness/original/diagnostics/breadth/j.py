from fractions import Fraction as _F
from itertools import combinations
from math import isqrt

import numpy as np
from scipy.optimize import linprog

from law import _record, _worlds


def _cost(k):
    return np.maximum(0, 32 - 5 * k)


def _root(z):
    return _F(isqrt(int(z * 10**12)) + 1, 10**6)


def _chain(x):
    i, j = np.indices((8, 8)).reshape(2, -1)
    cap = np.concatenate([np.bincount(8 * p + q, minlength=64)
                          for p, q in zip(x.T[:-1], x.T[1:])])
    start, end = np.eye(8, dtype=int)[i].T, np.eye(8, dtype=int)[j].T
    zero = np.zeros_like(start)
    flow = np.block([[end, -start, zero], [zero, end, -start]])
    gain = np.r_[32 - 5 * (i + j), -5 * j, -5 * j]
    res = linprog(-gain, A_eq=flow, b_eq=np.zeros(16), bounds=list(zip(0 * cap, cap)))
    assert res.success
    paths = np.rint(res.x).astype(int)
    potentials = np.rint(-res.eqlin.marginals).astype(int)
    assert (paths >= 0).all() and (paths <= cap).all() and not (flow @ paths).any()
    ceiling = np.maximum(gain - potentials @ flow, 0) @ cap
    assert ceiling == gain @ paths
    return int(ceiling)


def _dual(features, counts, price):
    data = counts @ features
    res = linprog(-price, A_eq=features.T, b_eq=data)
    assert res.success
    weights = np.rint(-res.eqlin.marginals * 10**6).astype(int)
    residual = 10**6 * price - features @ weights
    shift = int(residual.max())
    assert np.all(features @ weights + shift >= 10**6 * price)
    return _F(int(data @ weights) + int(counts.sum()) * shift, 10**6)


def _main():
    passing = np.vstack([w.pass3[w.ok] for w in _worlds().values()])
    x = np.minimum(7, passing.reshape(-1, 4, 64).sum(2))
    n = len(x)
    truth = int(_cost(passing.sum(1)).sum())
    assert (n, truth) == (1756, 7619)
    grid = np.indices((8,) * 4).reshape(4, -1).T
    price = _cost(grid.sum(1))
    count = np.bincount(x @ [512, 64, 8, 1], minlength=len(grid))
    assert count @ price == truth

    def _emit(k, name, inputs, amount, obstacle, kind="bound"):
        amount = _F(amount)
        if kind == "refuted":
            assert amount < truth
        elif kind == "exact":
            assert amount == truth
        else:
            assert amount >= truth
        _record(f"j{k:02}", name, inputs, kind,
                f"fresh {float(amount / 65536):.8f} vs {truth / 65536:.8f}", obstacle)

    marg = np.stack([np.bincount(t, minlength=8) for t in x.T])
    product = marg[np.arange(4), grid].prod(1)
    _emit(1, "Independent group convolution", "four clipped histograms",
          _F(int(product @ price), n**3), "shared histories induce dependence", "refuted")
    _emit(2, "Comonotone rearrangement", "four clipped histograms",
          int(_cost(np.sort(x, axis=0).sum(1)).sum()), "small counts can coincide")
    loss = 32 - 5 * x.sum(1)
    _emit(3, "Cauchy on signed loss", "clipped means and cross moments",
          (int(loss.sum()) + _root(n * int(loss @ loss))) / 2, "large negative losses dominate variance")
    corner = 32 * (7 - grid).prod(1)
    assert (corner >= price * 7**4).all()
    _emit(4, "Multilinear corner envelope", "mixed deficit product",
          _F(int(count @ corner), 7**4), "interior mixed deficits still cost mass")
    high = grid.max(1)
    used = (grid > 0).sum(1)
    order = _cost(high + used - (high > 0))
    assert (order >= price).all()
    _emit(5, "Largest count and occupancy", "maximum by occupied group count",
          int(count @ order), "loses multiplicity outside the largest group")
    energy = (grid**2).sum(1)
    floor = np.full(int(energy.max()) + 1, 29)
    np.minimum.at(floor, energy, grid.sum(1))
    assert (_cost(floor[energy]) >= price).all()
    _emit(6, "Integer energy inversion", "histogram of within-group squared counts",
          int(count @ _cost(floor[energy])), "energy collisions obscure the sum")
    low = (grid // 2 * 2).sum(1)
    secant = (4 + low - grid.sum(1)) * _cost(low) + (grid.sum(1) - low) * _cost(low + 4)
    assert (secant >= 4 * price).all()
    _emit(7, "Coarse box chords", "cell masses and first moments after dropping low bits",
          _F(int(count @ secant), 4), "needs moments of jointly rounded sums")
    _emit(8, "Capacitated path packing", "three adjacent pair tables", _chain(x),
          "needs exact consistent edge capacities for sharpness")
    pairs = np.hstack([np.eye(64, dtype=int)[8 * grid[:, i] + grid[:, j]]
                       for i, j in combinations(range(4), 2)])
    _emit(9, "Pairwise transport dual", "six clipped pair tables", _dual(pairs, count, price),
          "states grow exponentially in group count")

    a = np.minimum(7, x[:, 0] + x[:, 3])
    b = np.minimum(7, x[:, 1] + x[:, 2])
    joint = np.bincount(8 * a + b, minlength=64).reshape(8, 8)
    i, j = np.indices((8, 8))
    h = _cost(i + j)
    assert (joint * h).sum() == truth
    row, col = joint.sum(1), joint.sum(0)
    prod = np.outer(row, col)
    diff = n * joint - prod
    base = _F(int((prod * h).sum()), n)
    ratio = max(_F(int(p), int(q)) for p, q in zip(joint.flat, prod.flat) if q)
    _emit(10, "Density ratio domination", "two marginals and maximum likelihood ratio",
          base * n * ratio, "rare concentrated atoms inflate the multiplier")
    chi = sum(_F(int(d)**2, int(q)) for d, q in zip(diff.flat, prod.flat) if q)
    residual = n * n * h - n * ((h @ col)[:, None] + row @ h) + int((prod * h).sum())
    norm = sum(int(q) * int(r)**2 for q, r in zip(prod.flat, residual.flat))
    _emit(11, "Pearson interaction projection", "two marginals and chi-square divergence",
          base + _root(chi * norm) / n**3, "needs a uniform dependence estimate")
    _emit(12, "Total variation correction", "two marginals and absolute cell errors",
          base + _F(8 * int(abs(diff).sum()), n), "cancellation requires both exact marginals")
    vertical = diff.cumsum(1)
    _emit(13, "Conditional transport distance", "sum of conditional CDF distances",
          base + _F(5 * int(abs(vertical).sum()), 2 * n), "charges displacements away from cutoff")

    cdf = joint.cumsum(0).cumsum(1)
    disc = diff.cumsum(0).cumsum(1)
    weights = 3 * (i + j == 5) + 2 * (i + j == 6)
    assert np.array_equal(weights[::-1, ::-1].cumsum(0).cumsum(1)[::-1, ::-1], h)
    _emit(14, "Quadrant mixing", "two marginals and maximum quadrant excess",
          base + _F(32 * int(disc.max()), n), "worst discrepancy can lie off the cutoff")
    u, v = row.cumsum(), col.cumsum()
    envelope = np.minimum.reduce([cdf[t, t] + np.maximum(u[i] - u[t], 0)
                                  + np.maximum(v[j] - v[t], 0) for t in range(8)])
    assert (envelope >= cdf).all()
    _emit(15, "Diagonal extension", "marginals and same-threshold coincidences",
          int((weights * envelope).sum()), "off-diagonal tails need tighter control")
    pair_features = np.column_stack([np.eye(8, dtype=int)[i.ravel()],
                                     np.eye(8, dtype=int)[j.ravel()], (i * j).ravel()])
    _emit(16, "Covariance constrained coupling", "two marginals and one mixed moment",
          _dual(pair_features, joint.ravel(), h.ravel()), "the mixed moment needs both groups")
    d, e = _cost(a), 5 * b
    t, s = int(d @ e), int((d * e) @ (d + e))
    _emit(17, "Reciprocal overlap credit", "first deficit and two mixed products",
          int(d.sum()) - (_F(t**2, s) if s else 0), "third order products can overprice overlap")
    coarse = a // 2 + b // 2
    bits = a % 2 + b % 2
    whole = int(_cost(2 * coarse).sum())
    saving = 5 * int(bits[coarse < 3].sum()) + 2 * int((bits[coarse == 3] > 0).sum())
    _emit(18, "Binary carry separation", "coarse sums and two conditional bit totals",
          whole - saving, "low bits still matter on the boundary", "exact")
    r, s = 16 - 5 * a, 16 - 5 * b
    crossed = r * s < 0
    credit = np.searchsorted([1, 5, 10, 15], np.minimum(abs(r), abs(s)), side="right")
    paid = int(np.maximum(r, 0).sum() + np.maximum(s, 0).sum())
    saved = int(np.array([0, 1, 5, 10, 15])[credit[crossed]].sum())
    _emit(19, "Opposite sign cancellation", "half-loss means and four opposite tail counts",
          paid - saved, "needs lower bounds on cancellations")
    signed = 32 - 5 * (i + j)
    sums = (signed * joint).sum(1)
    deviation = abs(signed * row[:, None] - sums[:, None])
    forecast = sum(max(0, int(sums[k])) + _F(int(joint[k] @ deviation[k]), 2 * int(row[k]))
                   for k in range(7) if row[k])
    _emit(20, "Conditional mean deviation", "row means and absolute deviations",
          forecast, "spends deviations even without a cutoff crossing")
    majorant = _cost(i) * _cost(j)
    assert (majorant >= 32 * h).all()
    _emit(21, "Separate positive deficits", "joint product of positive part losses",
          _F(int((joint * majorant).sum()), 32), "positive deficits can cancel")
    _emit(22, "Mixed differences on the cutoff", "thirteen cross-threshold counts",
          int((weights * cdf).sum()), "needs joint small-count tails on one history", "exact")


if __name__ == "__main__":
    _main()
