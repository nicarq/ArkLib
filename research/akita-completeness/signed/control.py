from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import accumulate, pairwise
from math import ceil, factorial

import quote as q

if not __debug__:
    raise RuntimeError("Use assertions.")


def distribution(n):
    z = [1]
    for j in range(n):
        w = 1 if j % 4 == 0 else 2
        w *= 128 // n
        a = [0] * (len(z) + w * 64)
        for k, c in Counter(w * x * x for x in range(-8, 8)).items():
            for t, p in enumerate(z):
                a[t + k] += p * c
        z = a
    assert sum(z) == 16**n
    if n == 128:
        assert list(accumulate(z)) == q.CDF
    else:
        assert z == q.half_grid()
    return z


@cache
def expansion(key):
    i, kind = key
    data = distribution_values if kind < 2 else half_values
    p = q.P[i]
    mu, table = q.stats(i)
    if kind:
        prices = []
        for e in range(14337):
            a, b, c, d, h = q.COEFFICIENTS[i]
            x = e - 4816
            s = (((h * x + 400 * d) * x + 400**2 * c) * x + 400**3 * b) * x + 400**4 * a
            assert s == q.quartic(i, e) and s >= q.DEN * p[e]
            prices.append(1 - (-s // q.DEN))
        gaps = [q.quartic(i, e + 1) - q.quartic(i, e) for e in range(14336)]
        assert gaps == sorted(gaps)
        assert sum(n * x for n, x in zip(data, p, strict=True)) > (mu - 1) * sum(data)
        table = q.upper(i, kind == 2)
        p = prices
    v = [0] * 25
    for a, c in zip(p, data, strict=True):
        for n in range(25):
            v[n] += c
            c *= a - mu
    if not kind:
        assert -q.MASS < v[1] <= 0
    assert tuple(ceil(F(abs(x), sum(data))) for x in v) == table
    return [F(t, factorial(r)) for r, t in enumerate(table)]


def times(x, y):
    w = [F()] * 25
    for i, a in enumerate(x):
        for j, b in enumerate(y[: 25 - i]):
            w[i + j] += a * b
    return w


@cache
def power(i, n):
    if n == 1:
        return expansion(i)
    t = power(i, n // 2)
    y = times(t, t)
    return times(y, expansion(i)) if n % 2 else y


def integer_upper(t, k):
    v = 1
    while v**k < t:
        v *= 2
    lo = v // 2 if v > 1 else 0
    while lo + 1 < v:
        mid = (lo + v) // 2
        if mid**k < t:
            lo = mid
        else:
            v = mid
    assert (v - 1) ** k < t <= v**k
    return v


def costs(response=False):
    groups = {}
    for slot in range(3312, 3312 + 2400):
        j = slot % 512
        band = sum(j >= a for a in (80, 240, 272))
        i = (slot - 3312) // 8
        groups.setdefault(i // 10 if i < 290 else i - 261, Counter())[band] += 1
    assert len(groups) == 39
    totals = {k: 0 for k in range(2, 25, 2)}
    for b, g in groups.items():
        half = response and b % 12 in (0, 1, 2, 3, 4, 5, 10, 11) and b < 12
        count = 2 if half else 1
        kind = count if response else 0
        val = [F(1)] + [F(0)] * 24
        for i, n in g.items():
            val = times(val, power((i, kind), n * count))
        for k in totals:
            totals[k] += F(integer_upper(val[k] * factorial(k) * F(201, 200), k), count)
    norms = {r: F(3 * n, 5) / q.G for r, n in totals.items()}
    assert norms == q.total_cost(response)
    if not response:
        assert min((v * F(5, 4)) ** r for r, v in norms.items()) < F(49, 10**16)
    return norms


def guard(norms):
    out = {}
    p = F()
    for v, n in q.denoms(norms):
        a = 1 - 1 / v
        assert F(0) <= a <= q.GUARD
        assert a == q.GUARD or any(a**r * p >= t**r for r, t in norms.items())
        p += n
        out[p] = v
    assert p == 1
    return out


def prices(i):
    out = {}
    p = F()
    seen = 0
    bins = iter(
        reversed(
            [(x, y) for x, y in zip(q.P[i], distribution_values, strict=True) if y]
        )
    )
    x, y = next(bins)
    for w, n in q.quantile(i):
        while F((seen + y) * 201, 200 * 16**128) <= p:
            seen += y
            x, y = next(bins)
        assert x == w and F(seen * 201, 200 * 16**128) <= p
        p += n
        out[p] = w
    assert p == 1
    return out


def list_check(bounds, cap):
    prices = q.tops(bounds, cap)
    assert all(0 <= a <= cap and t > 0 for a, t in prices)
    assert all(a >= b for (a, _), (b, _) in pairwise(prices))
    endpoints = list(accumulate(t for a, t in prices))
    assert endpoints[-1] == 1
    values = {p: a for p, (a, t) in zip(endpoints, prices, strict=True)}
    targets = dict(zip(q.GRIDP, bounds[1:] + [cap], strict=True))
    total = F()
    full = sum(x * t for x, t in prices)
    weight = F()
    for r, l in pairwise(sorted({0}.union(values, targets), reverse=True)):
        weight = values.get(r, weight)
        if r in targets:
            assert total + targets[r] * r <= full
        total += (r - l) * weight
    return values


def compare(i, r, den, charge, cells):
    return compare_bounds(i, q.joint(r), den, charge, cells)


def compare_bounds(i, rows, den, charge, cells):
    from pair import tariff

    v = list_check([x if i <= 1 else y for x, y, z in rows], 41000)
    h = list_check([z - 296 for x, y, z in rows], 1261)
    jumps = tariff(i)
    j = l = F()
    values = [None] * 5
    bins = [v, h, den, charge, cells]
    for hi, lo in pairwise(sorted({0}.union(*bins), reverse=True)):
        values = [m.get(hi, z) for m, z in zip(bins, values, strict=True)]
        x, b, d, r, price = values
        (a, s), (c, t) = next(
            ((a, s), (c, t)) for (a, s), (c, t) in pairwise(jumps) if a <= b + 296 <= c
        )
        e = s + (b + 296 - a) * (t - s) / (c - a)
        u = x**4 / e**4
        j += (hi - lo) * price * d * F(ceil(u * 10**18), 10**18)
        l += (hi - lo) * price * r * F(ceil(max(F(0), u - 1) * 10**18), 10**18)
    return j, l


def report():
    bars = guard(costs())
    charge = guard(costs(True))
    assert charge != bars
    z = y = 0
    cases = 0
    for i in range(4):
        cells = prices(i)
        for r, n in q.rows(i).items():
            j, l = compare(i, r, bars, charge, cells)
            multiplier = F(200, 199) * F(37, 25000) * q.M[i] * n / q.G
            z += j * multiplier
            y += l * multiplier
            cases += 1
    extra = F(426794, 10**15)
    a = ceil((z + extra + F(1, 2**490)) * 10**9)
    b = ceil((y + extra * 5 * F(200, 199) * q.S / q.G) * 10**9)
    print(
        "moment orders, reserve intervals, cell tests, profiles",
        12,
        len(bars),
        4 * len(bars),
        cases,
    )
    print("finer grid at 10^-12", ceil(z * 10**12), ceil(y * 10**12))
    print("L3 and response upper bounds in parts per billion", a, b)
    assert a == 2429921 and b == 33


if __name__ == "__main__":
    distribution_values = distribution(128)
    half_values = distribution(64)
    report()
