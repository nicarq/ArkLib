import json
import sys
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import ceil
from pathlib import Path

import activity_price
import anglescan
import capped_menu
from finish import total_price
from levels import COUNTS, DECREASE, RANGE, activate
from lp import simplex
from settle import angular

assert __debug__
DEN = 64**12


@cache
def moments():
    data = json.loads(Path("moments.json").read_text())
    return [[Q(y) for y in x] for x in data]


@cache
def proposals():
    pars = [[Q(v) for v in row] for row in json.loads(Path("exact.json").read_text())]
    return [*moments(), [sum(t) / 16 for t in zip(*pars[:16], strict=True)], pars[16]]


@cache
def grid(step):
    q = []
    for n, taps in enumerate(capped_menu.X):
        for j in range(0, 129 - n, step):
            c = 128 - n - 2 * j
            lo = max(n - 128, c - 2 * (step - 1))
            values = [(d, d * d) for d in range(lo, c + 1, 2)]
            q.append((n, j, taps, values, min(values, key=lambda p: p[1])))
    return q


@cache
def points(h):
    return (0, -h, h) if h in COUNTS else (0, h)


@cache
def model(step, h, k, ratio):
    mu = proposals()[k]
    rows = []
    for n, d, taps, costs, (c, c2) in grid(step):
        v = [1, *[float(u - Q(y, DEN)) for u, y in zip(mu[1:13], taps, strict=True)]]
        for f in points(h):
            base = h * ratio // 100
            credit = DECREASE * COUNTS.get(h, 0)
            rates = [(base - abs(f)) / 1e6]
            if credit:
                rates.append((base - credit - max(f, 0)) / 1e6)
            rows.append(
                [*v, *rates, float(mu[13] - Q(c, 128)), float(mu[14] - Q(c2, 16384))]
            )
    return rows


def charge(step, h, vals, k, ratio):
    base = model(step, h, k, ratio)
    top = max(vals)
    try:
        z = simplex(base, [top - v for v in vals])
    except RuntimeError:
        return
    coefs = [round(x) for x in z[1:13]]
    beta = round(z[13] / 1e6)
    theta = round(z[14] / 1e6) if h in COUNTS else 0
    a, b = map(round, z[-2:])
    if min(*coefs, beta, theta, a, b) < 0:
        return
    prices = [a * c * 128 + b * c * c for c in range(-128, 129)]
    mat = [sum(x * y for x, y in zip(row, coefs, strict=True)) for row in capped_menu.X]
    v = iter(vals)
    intercept = None
    for n, d, taps, costs, start in grid(step):
        m = min(prices[c + 128] for c, c2 in costs)
        price = max(next(v) - abs(f) * beta - max(f, 0) * theta for f in points(h))
        x = price * DEN - m * (DEN // 16384) - mat[n]
        if intercept is None or x > intercept:
            intercept = x
    assert next(v, None) is None
    prior = moments()[2:] if k == 2 else moments()[:2]
    fee = max(
        sum(x * y for x, y in zip(coefs + [a, b], r[1:], strict=True)) for r in prior
    )
    result = ceil(Q(intercept, DEN) + fee) - theta * DECREASE * COUNTS.get(h, 0)
    return (beta + theta, result, [intercept, *coefs, a, b, beta, theta])


def run(sl, step, ratio):
    activate()
    db = angular(sl)
    for h in RANGE[1:]:
        plans = json.loads(Path("plans" + str(h) + ".json").read_text())
        history = []
        cnt = 0
        for j, m in product(range(4), anglescan.CHANNELS):
            vals = [db[f, j, m, n][d] for n, d, *rest in grid(step) for f in points(h)]
            for k in range(len(proposals())):
                price = charge(
                    step, h, vals, k, max(ratio, 45) if h in COUNTS else ratio
                )
                if price is None:
                    continue
                b, x, coefficients = price
                record = [sl, j, 0, int(k == 2), "branch", m, b, x]
                plans.append(record)
                history.append([*record, coefficients])
                cnt += 1
        print("priced", h, cnt, len(plans), flush=True)
        Path("more" + str(h) + ".json").write_text(json.dumps(plans))
        Path("prices" + str(h) + ".json").write_text(json.dumps(history))
    paid = activity_price.evaluate_all(sl)
    print("integrated", total_price(paid, Q(sl, 16)))


if __name__ == "__main__":
    run(*map(int, sys.argv[1:]))
