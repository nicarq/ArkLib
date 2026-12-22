from fractions import Fraction as F
from pathlib import Path

from basket import BILLION, SHARE, SLOPE, costs, merge, payment, thresholds
from coefficients import guides
from columns_paid import (
    ACC,
    GAIN,
    OPTIONS,
    RATE_DEN,
    placement,
    prices,
    radius,
    tangent,
    upper,
)
from offers import RATE
from prior import TESTS, intervals, log_ceiling, positive_root


def intercepts(rows, curves, points, tests):
    bills = {key: {} for key in tests}
    for (i, l), curve in curves.items():
        for key in tests:
            bills[key][i, l] = tangent(curve, points[i], l, *key)
    values = {}
    for key, bill in bills.items():
        a = {0: 0}
        for i, l, h in rows:
            a = merge(a, {j: bill[i, l + j] for j in range(h + 1)})
        assert a[32] == upper(rows, bill)
        values[key] = {k: F(a[80 - k], 64 * ACC) for k in range(59)}
    return values


def menu():
    rows = placement()
    curves = {(i, l + j): None for i, l, h in rows for j in range(h + 1)}
    for i, l in curves:
        curves[i, l] = prices(i, l)
    inputs, _ = guides()
    direct = intercepts(rows, curves, [v[0] for v in inputs], OPTIONS)
    prior = []
    data = Path(__file__).with_name("early.txt").read_text().splitlines()
    extras = {}
    for row in data:
        u, v, *fields = row.split()
        p, s, a, t = map(int, fields)
        assert (p, s) in TESTS and min(a, t) > 0
        extras.setdefault((F(u), F(v)), []).append((p, s, a, t))
    for (l, h, gamma), tests, points in intervals():
        options = [(*k, *v) for k, v in tests.items()]
        options.extend(extras.pop((l, h), []))
        intercept = intercepts(rows, curves, points, options)
        prior.append((l, h, gamma, options, intercept))
    assert not extras
    return direct, prior


def prior_radii(items, k, c):
    best = {}
    for l, h, gamma, options, intercepts in items:
        current = {}
        for key in options:
            p, s, a, t = key
            gap = RATE - intercepts[key][k] - F(a, RATE_DEN) * c
            limit = 10**5
            for x in (l, h):
                v = (gap - gamma * log_ceiling(x)) / x * F(GAIN, t) ** p
                limit = min(limit, positive_root(max(v, 0), p))
            current[p, s] = max(current.get((p, s), 0), limit)
        for key in TESTS:
            best[key] = min(best.get(key, 10**5), current[key])
    return [best[key] for key in TESTS]


def main():
    limits = thresholds()
    old = payment(costs(SHARE), SLOPE)
    budget = F(old[-1], BILLION)
    direct, prior = menu()
    cases = [("base", 48, F(old[0], 10**6))] + [
        (150 + k, k, limits[k]) for k in range(59)
    ]
    print("image count, cutoff in millionths, 26 radii with point, 12 before point")
    for name, k, c in cases:
        post = [radius(key, direct[key][k], c) for key in OPTIONS]
        prev = prior_radii(prior, k, c)
        assert min(post + prev) > 0, (name, prev)
        print(name, int(10**6 * c), *post, *prev)
    print("power, shift and sufficient raw norms for original 198 and full 208")
    pair = [prior_radii(prior, k, c) for _, k, c in (cases[0], cases[-1])]
    for (p, s), radii in zip(TESTS, zip(*pair, strict=True), strict=True):
        print(p, s, *(positive_root(budget * r**p, p) for r in radii))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
