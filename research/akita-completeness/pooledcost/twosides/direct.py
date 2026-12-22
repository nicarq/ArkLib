import sys
from pathlib import Path
from math import ceil, comb
from fractions import Fraction as F
from gains import ROOT

sys.path.insert(0, str(ROOT / "pooledcost"))
from cover import windows, amounts
from certificate import (
    S,
    alpha,
    baseline,
    centers,
    coefficients,
    correction,
    d,
    den,
    deterministic,
    floor,
    g,
    gamma,
    grid,
    halves,
    m,
    offset,
    prices,
    qf,
    unsplit,
)

from planchecks import sig, fzero, outer, supplement
from itertools import combinations


def placement():
    for j in range(256, 640):
        w = windows(6 * j // 256) & windows((6 * j + 5) // 256)
        assert w and w <= {16, 17}
        yield (12, min(w)), ()
    for i in range(1365, 2560):
        w = windows(6 * i // 256) & windows((6 * i + 5) // 256)
        assert w and w <= {19, 20, 21, 22}
    rs = tuple(range(4, 10))
    arms = sorted(set().union(*(sig(i) for i in range(1024))))
    starts = [(12, 19)] + [(13, b) for b in (19, 20, 21, 22)]
    signs = [sig(i) for i in range(1024)]
    for t in combinations(arms, 6):
        yield (12,), tuple((k, rs) for k in t)
    for t in combinations(arms, 3):
        for bs in starts:
            yield bs + t, ()
    aug = [sig(i) | outer(i) for i in range(1024)]
    for n in (1, 2, 3, 4, 5):
        for t in combinations(arms, n):
            subset = [i for i, s in enumerate(signs) if s <= set(t)]
            if set().union(*(signs[i] for i in subset)) != set(t):
                continue
            for extra0 in ((), (6,), (9,), (6, 9)):
                target = set(t + extra0)
                tiny = [i for i in subset if aug[i] <= target]
                if set().union(*(aug[i] for i in tiny)) != target:
                    continue
                extra = supplement(tiny, target)
                yield (12,), tuple((k, rs) for k in t) + extra
            if n < 3:
                for bs in starts:
                    yield bs + t, tuple(fzero(subset, range(1, 10)).items())


def errors():
    assert max(comb(65, k) * 2**k for k in range(32)) == comb(65, 31) * 2**31
    p = F(comb(65, 31), 2**98)
    e = (
        F(1, 2**41)
        + p
        + 64
        * (
            F(1, 2**129)
            + F(1, 2**767)
            + F(2**32, qf) ** 256 / 2**256
            + F(1, 2**12000)
            + F(1, 2**289)
            + F(1, qf**128)
            + F(12, qf**4)
            + F(1, qf**16)
            + F(1, 2**19450)
        )
    )
    d = F(1003291, 10**6)
    assert e * d < F(1, 2**34)
    print(
        "Q1 vanishing conditional on high E1, new selected errors",
        float(p),
        float(e * d),
    )


def compare():
    errors()
    choose = F(1003291, 10**6)
    density = choose * F(2**32, qf) ** 1280
    knee = floor + (F(4, 5) * g / alpha - baseline) / unsplit
    loss = []
    half_loss = []
    clip = 6200
    for i, p in enumerate(prices):
        a, b, c = centers[i]
        cost = 0
        for t, n in enumerate(grid):
            u = t - 4816
            polynomial = sum(
                x * u**j * 400 ** (4 - j) for j, x in enumerate(coefficients[i])
            )
            cost += n * max(
                0, (p[t] - a) * den, polynomial - c * den - int(den * offset[i])
            )
        loss.append(F(cost, den * 16**128))
        half_loss.append(
            F(sum(n * max(0, p[2 * t] - b + 1) for t, n in enumerate(halves)), 16**64)
        )
    expected = F(sum(n * max(0, clip - t) for t, n in enumerate(grid)), 16**128)
    keys = set(placement())
    slopes = {}
    for i, k in sorted(set().union(*(set(amounts(key)) for key in keys))):
        p = prices[i]
        t0 = k * 4816 // m[i]
        s = p[t0 + 1] - p[t0]
        h = max(s * u - m[i] * (p[u // m[i]] - p[0]) for u in range(14336 * m[i] + 1))
        h = max(
            h, m[i] * max(s * t - p[t] + p[0] for t in range(14337)) + s * (m[i] - 1)
        )
        assert h >= 0 and s > 0 and 0 < k <= m[i]
        slopes[i, k] = s, h
    from functools import cache

    @cache
    def evaluate(key):
        blocks, rows = key
        cap = 0
        grid_cost = F(0)
        for (i, k), n in amounts(key).items():
            s, h = slopes[i, k]
            cap += 8 * n * (k * s * clip - h)
            grid_cost += 8 * n * k * (s * expected + loss[i] / unsplit)
        for b, rs in [(b, range(10)) for b in blocks] + list(rows):
            if b in (0, 1, 2, 3, 4, 5, 10, 11):
                grid_cost += sum(
                    8
                    * half_loss[int(j >= 80) + int(j >= 240) + int(j >= 272)]
                    / unsplit
                    for r in rs
                    for j in [(3312 + 80 * b + 8 * r) % 512]
                )
        if 19 in blocks:
            assert cap <= 60 * 10**9
            grid_cost += 60 * 10**9 - cap
            cap = 60 * 10**9
        assert 0 <= cap and knee + cap < S / d
        assert d * g <= 5 * alpha * unsplit * (S - d * (knee + cap))
        return cap - ceil(density * grid_cost), cap, ceil(density * grid_cost)

    print("keys", len(keys))
    for condition in (
        lambda b: b == (12,),
        lambda b: 12 in b and len(b) > 1,
        lambda b: 12 not in b,
    ):
        z = min((evaluate(k), k) for k in keys if condition(k[0]))
        print(z)
    for k in sorted(keys, key=lambda k: (evaluate(k), k))[:4]:
        print(evaluate(k), k)
    saving = min(map(evaluate, keys))[0]
    value = (
        5 * gamma * (S - d * (knee + saving)) / g
        + correction
        + deterministic * (F(1, 2**76) + F(1, 2**34))
    )
    print("gain", saving, "upper ppb", ceil(value * 10**9))
    assert (
        len(keys) == 13608
        and saving == 3948604377
        and ceil(value * 10**9) == 12304657178
    )


if __name__ == "__main__":
    compare()
