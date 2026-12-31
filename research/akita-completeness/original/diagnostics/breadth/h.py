from collections import Counter
from fractions import Fraction as _Q
from math import isqrt, prod

import numpy as np

from law import _matrix, _record, _signs, _worlds


def _mean(xs):
    xs = list(xs)
    return sum(xs, _Q()) / len(xs)


def _root(x, degree=2, lower=False):
    scale = 10**10
    n = int(x * scale**degree)
    if degree == 2:
        r = isqrt(n)
    else:
        r = 0
        for k in reversed(range((n.bit_length() + 2) // 3)):
            if (r + (1 << k))**3 <= n:
                r += 1 << k
    y = _Q(r, scale)
    assert y**degree <= x < (y + _Q(1, scale))**degree
    return y if lower or y**degree == x else y + _Q(1, scale)


def _weight(p):
    return (1 - (1 - p)**4096) / p if p else _Q(4096)


def _assignment(p, g, v):
    costs = {0: _Q()}
    for cap, rate in zip(p, v):
        expanded = {}
        for mask, cost in costs.items():
            for j, value in enumerate(g):
                bit = 1 << j
                if mask & bit or value > cap:
                    continue
                taken = mask | bit
                expanded[taken] = max(expanded.get(taken, 0), cost + rate * value)
        costs = expanded
    return costs[(1 << len(g)) - 1] / len(g)


def _convolution(w, h):
    dist = Counter({(0,) * 16: 1})
    for tap in _matrix(w.x).T.tolist():
        expanded = Counter()
        for state, count in dist.items():
            for sign in (-1, 1):
                out = tuple(x + sign * t for x, t in zip(state, tap))
                expanded[out] += count
        dist = expanded
    values = {}
    for row, cost in zip(w.raw.tolist(), h.tolist()):
        assert values.setdefault(tuple(row), cost) == cost
    passed = {y: n for y, n in dist.items() if min(y) >= -150 and max(y) <= 126}
    assert sum(dist.values()) == len(h)
    return len(dist), _Q(sum(n * values[y] for y, n in passed.items()), 32 * len(h))


def _prefix(w):
    a = _matrix(w.x)
    fixed = _signs()[::8, :5] @ a[:, :5].T
    slack = abs(a[:, 5:]).sum(axis=1)
    safe = ((fixed - slack >= -150) & (fixed + slack <= 126)).all(axis=1)
    assert np.all(w.ok.reshape(-1, 8)[safe])
    return _Q(int(safe.sum()), len(safe))


def _fresh_screens(ok, h, violations):
    i = ok.astype(int)
    n = len(h)
    b = int(i.sum())
    a = int(h.sum())
    baseline = _Q(a * b, n)
    error = _Q()
    for k in range(8):
        j = np.arange(n) ^ (1 << k)
        error += _root(_Q(int(((i - i[j])**2).sum()) * int(((h - h[j])**2).sum()))) / 4
    flipped = i[::-1]
    midpoint = _Q(int((h * (i + flipped)).sum()), 2)
    penalty = _Q(int(abs(i - flipped).sum()) * int(abs(h - h[::-1]).max()), 4)
    m1 = int(h @ violations)
    m2 = int(h @ (violations**2))
    return [baseline + error, int(np.sort(h)[n-b:].sum()), midpoint + penalty,
            a - m1 + (m2 - m1) // 2, a - (_Q(m1**2, m2) if m2 else 0)]


def _run():
    worlds = list(_worlds().values())
    ok = np.stack([w.ok for w in worlds])
    h = np.stack([np.maximum(0, 32 - 5 * (w.p * 256).astype(int)) for w in worlds])
    assert ok.shape == h.shape == (8, 256)
    assert (int(ok.sum()), int((h[ok] == 32).sum()), int((h[ok] > 0).sum())) == (1756, 74, 407)
    p = [_Q(int(row.sum()), 256) for row in ok]
    q = [1 - x for x in p]
    g = [_Q(int(row.sum()), 8192) for row in h * ok]
    weights = list(map(_weight, p))
    assert _weight(_Q(0)) == 4096 and _weight(_Q(1)) == 1
    v = [1/x if x else _Q(4096) for x in p]
    assert all(w <= t and w*x == 1 - (1-x)**4096 for x,w,t in zip(p,weights,v))
    assert _mean(x*w for x,w in zip(p,weights)) < 1
    selected_rows = [a*w for a,w in zip(g, weights)]
    s, f, mass = _mean(selected_rows), _mean(g), _mean(p)

    assert f == _Q(60952, 524288) and int(s * 10**12) == 188660182249

    def report(key, name, inputs, value, obstacle, kind="bound", target=s, detail=""):
        if kind == "bound":
            assert value >= target, key
        elif kind == "exact":
            assert value == target, key
        elif kind == "refuted":
            assert value < target, key
        metric = "fresh" if target == f else "selected"
        summary = f"{metric} {float(value):.8f} vs {float(target):.8f}{detail}"
        _record(f"h{key:02}", name, inputs, kind, summary, obstacle)

    report(1, "Pooled acceptance", "global fresh charge and mean admission",
           f * _weight(mass), "retries keep the same setup", "refuted")
    sign_independent = [_Q(int(row.sum()), 8192) * x * w for row,x,w in zip(h,p,weights)]
    bad = [str(j) for j,(est,cost) in enumerate(zip(sign_independent,selected_rows)) if est < cost]
    assert bad == ["7"]
    report(2, "Conditional sign independence", "setup means of admission and extended cost",
           _mean(sign_independent), "undercharges setups " + ",".join(bad), "diagnostic")
    report(3, "Uniform density ceiling", "minimum positive admission and fresh charge",
           max(v)*f, "one rare low admission dominates")
    strips = [(t*f + _mean(max(0, 1-t*x) if x else 0 for x in p), t) for t in set(v)]
    upper,t = min(strips)
    report(4, "Excess above density cutoff", "fresh charge and setup admission distribution",
           upper, "requires small excess on all low admission histories", detail=f" cutoff {t}")
    report(5, "Cubic likelihood moment", "third density moment under fresh passes",
           _root(f*f*_mean(x*t**3 for x,t in zip(p,v)), 3), "inverse square admission tail")
    reach = _mean(x*t for x,t in zip(p,v))
    dv = _mean(x*t*t for x,t in zip(p,v)) - reach**2/mass
    dh = _Q(int((ok*h*h).sum()), ok.size*32**2) - f*f/mass
    report(6, "Centered density covariance", "second density and cost moments on passes",
           reach*f/mass + _root(dv*dh), "needs a fresh second cost moment")
    radius = _mean(x*(t + 1 - 2*_root(t,lower=True)) for x,t in zip(p,v))
    report(7, "Square root density distance", "fresh charge and Hellinger radius",
           (_root(f) + _root(radius))**2, "additive distance overwhelms rare events")
    reciprocal = _mean((x-a)*x for x,a in zip(p,g))
    report(8, "Complement via reciprocal density", "mixed admission and fresh clean mass",
           reach - (mass-f)**2/reciprocal, "near equality required on the complement")
    report(9, "Two proposals then unit debt", "one shared setup and two fresh attempts",
           _mean(a*(1+r)+r*r for a,r in zip(g,q)), "residual second rejection moment")
    floor = min(x for x in p if x)
    report(10, "Reciprocal chord", "admission floor and one mixed charge moment",
           _mean(a*(1+r/floor) for a,r in zip(g,q)), "needs a positive floor or a separate exception cost")
    report(11, "Feasible setup matching", "unordered admissions and fresh charges with cost at most admission",
           _assignment(p,g,v), "permutation uncertainty loses actual dependence")
    nodes = sorted(set(q))
    coefficients = [_weight(1-x) for x in nodes]
    poly = []
    for x in nodes:
        poly.append(coefficients[0])
        coefficients = [(c-coefficients[0])/(y-x) for c,y in zip(coefficients[1:],nodes[len(poly):])]
    mixed = [_mean(a*prod(r-x for x in nodes[:k]) for a,r in zip(g,q)) for k in range(len(nodes))]
    report(12, "Finite spectrum interpolation", "mixed rejection moments through degree " + str(len(nodes)-1),
           sum(c*b for c,b in zip(poly,mixed)), "degree grows with admission support", "exact")

    states, costs = [], []
    prefix = []
    blocks = []
    screens = []
    products = []
    for w, row, x, a in zip(worlds, h, p, g):
        count, cost = _convolution(w,row)
        assert cost == a
        states.append(count)
        costs.append(cost)
        rejected = (w.raw < -150) | (w.raw > 126)
        groups = rejected.reshape(256,4,4).any(axis=2).sum(axis=0)
        products.append(prod(1-_Q(int(b),256) for b in groups))
        for values, lower in [(prefix,_prefix(w)), (blocks,max(0,1-_Q(int(groups.sum()),256)))]:
            assert lower <= x
            bound = min(_Q(1), _weight(lower)*a)
            assert bound >= selected_rows[w.u]
            values.append(bound)
        ceilings = _fresh_screens(w.ok, row, rejected.sum(axis=1))
        assert all(b >= 8192*a for b in ceilings)
        screens.append(ceilings)

    report(13, "Signed sum convolution", "raw L2 output counts and one cost per distinct output",
           _mean(costs), "raw outputs may all differ", "exact", f,
           " states " + ",".join(map(str,states)))
    report(14, "Certified sign prefixes", "fresh charge and universally passing cylinders",
           _mean(prefix), "remaining signs can erase the admission floor")
    report(15, "L2 block rejection cover", "four block marginals and fresh charge per setup",
           _mean(blocks), "many blocks make the cover vacuous")

    def residual(a):
        return 8*256*a - 8*a.sum(axis=1,keepdims=True) - 256*a.sum(axis=0,keepdims=True) + a.sum()

    ri, rh = residual(ok.astype(int)), residual(h)
    base = int(((ok.astype(int)*ok.size-ri)*h).sum())
    remainder = _root(_Q(int((ri*ri).sum()) * int((rh*rh).sum())))
    report(16, "Additive setup and sign projection", "row and column means plus interaction norms",
           (base + remainder/ok.size)/(32*ok.size**2), "interaction norms need joint second moments", target=f)
    methods = [
        ("Sign flip covariance", "per-bit flip energies of admission and cost", "many influential signs"),
        ("Worst accepted ranks", "cost histogram and passing count by setup", "requires cost quantiles including rejects"),
        ("Antipodal midpoint", "even admission part and maximal odd cost", "asymmetric cutoffs create unmatched signs"),
        ("Two-site inclusion exclusion", "cost-weighted single and paired L2 rejections", "higher intersections can be large"),
        ("Weighted rejection second moment", "two moments of L2 rejection multiplicity under cost", "weak for variable multiplicity"),
    ]
    for key, ((name,inputs,limit), values) in enumerate(zip(methods,zip(*screens),strict=True),17):
        report(key,name,inputs,_mean(values)/8192,limit,target=f)
    product_value = _mean(a*_weight(x) for a,x in zip(g,products))
    assert product_value != s and any(x != y for x,y in zip(p,products))
    report(22, "Independent block normalization", "four marginal L2 block pass probabilities",
           product_value, "shared signs violate the product identity", "diagnostic",
           detail=f" wrong admissions {sum(x!=y for x,y in zip(p,products))}/8")


if __name__ == "__main__":
    _run()
