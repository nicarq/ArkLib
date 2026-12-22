import json
from fractions import Fraction as Q
from math import ceil
from pathlib import Path

from lp import simplex

assert __debug__
D = 64**12


def read(name):
    with open(name + ".json") as f:
        return json.load(f)


def priors():
    t = [[Q(x) for x in r] for r in read("exact")]
    assert len(t) == 19 and all(len(r) == 15 and r[0] == 1 for r in t)
    return [[sum(x) / 16 for x in zip(*t[:16], strict=True)], *t[16:]]


def reprice(z):
    y = {t: v for t, v in z}
    heights = []
    for t in range(65):
        if t in y:
            heights.append(y[t])
            continue
        x = max(q for q in y if q < t)
        j = min(q for q in y if q > t)
        heights.append(-(-((t - x) * y[j] + (j - t) * y[x]) // (j - x)))
    return heights


def prices():
    coarse = [reprice(z) for n, w, z in read("low-fine")]
    fine = {(n, j): reprice(z) for n, j, z in read("low-sectors")}
    rows = []
    for n in range(129):
        p = [(64 - n) ** k * 64 ** (12 - k) for k in range(1, 13)]
        for j in range(129 - n):
            c = 128 - n - 2 * j
            t = coarse[n] if j == 0 else list(map(min, coarse[n], fine[n, j]))
            rows.append(([*p, c * (D // 128), c * c * (D // 16384)], t))
    return rows


def compute():
    p = prices()
    knots = sorted({t for n, z, q in read("low-sectors") for t, v in q if 16 <= t < 64})
    result = []
    for h, r in enumerate(priors()):
        model = [
            [1, *[float(t) - x / D for t, x in zip(r[1:], pwr, strict=True)]]
            for pwr, z in p
        ]
        offers = []
        for j in knots:
            top = max(v[j] for _, v in p)
            w = simplex(model, [top - v[j] for _, v in p])
            fees = list(map(round, w[1:]))
            assert min(fees) >= 0 and len(fees) == 14
            i = max(
                v[j] * D - sum(a * b for a, b in zip(pwr, fees, strict=True))
                for pwr, v in p
            )
            value = ceil(Q(i, D) + sum(a * b for a, b in zip(r[1:], fees, strict=True)))
            offers.append([j, value, i, fees])
        result.append(offers)
        print("prior", h, "knot offers", [(j, v) for j, v, *tail in offers], flush=True)
    Path("event-prices.json").write_text(json.dumps(result))


def verify():
    values = []
    for row, r in zip(read("event-prices"), priors(), strict=True):
        t = [(t * 224, Q(v, 10**6)) for t, v, i, f in row]
        values.append(t + [(14336, Q(0))])
        for j, v, i, f in row:
            assert min(f) >= 0 and len(f) == 14 and 0 <= j < 64
            assert v == ceil(
                Q(i, D) + sum(a * b for a, b in zip(f, r[1:], strict=True))
            )
    coarse = {n: dict(z) for n, w, z in read("low-fine")}
    fine = {(n, j): dict(z) for n, j, z in read("low-sectors")}

    def val(row, j):
        a = max(k for k in row if k <= j)
        b = min(k for k in row if k >= j)
        return row[j] if a == b else Q(row[a] * (b - j) + row[b] * (j - a), b - a)

    count = 0
    for rules in read("event-prices"):
        for j, v, i, f in rules:
            for n in range(129):
                k = i + sum(
                    z * (64 - n) ** t * 64 ** (12 - t) for t, z in enumerate(f[:12], 1)
                )
                old = val(coarse[n], j)
                for J in range(129 - n):
                    c = 128 - n - 2 * J
                    z = k + (f[12] * 128 * c + f[13] * c * c) * (D // 16384)
                    rhs = old if J == 0 else min(old, val(fine[n, J], j))
                    assert z >= D * rhs
                    count += 1
    print("F0 integer checks", count)
    return values


if __name__ == "__main__":
    compute()
    verify()
