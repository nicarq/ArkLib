import sys
from collections import Counter
from fractions import Fraction as F
from itertools import pairwise
from math import ceil

import pair as q

sys.path.insert(0, str(q.ROOT))
from highcost.control import walls


def geometry():
    data = [[set() for _ in range(3)] for _ in range(512)]
    for b in range(16, 29):
        for u in range(1024):
            row, t = divmod(1024 * b + u - 15808, 128)
            assert 0 <= row <= 108
            half = (t // 16) * 2 + t % 2
            for d in range(3):
                j = (3 * u + d) % 512
                data[j][d].add((row, half))
    for low, middle, high in data:
        assert len(low | middle) == 52
        assert len({r for r, _ in high}) == 26
    for j in range(512):
        for d in range(3):
            assert (3 * (171 * (j - d) % 512) + d) % 512 == j
    print("lower half pairs and distinct high rows, columns", 52, 26, len(data))


def moments():
    def gaussian(mean):
        x = [1, 26 * 4760 + mean]
        for i in range(1, 80):
            x.append(
                ((2 * i + 26) * 4760 + mean) * x[-1] - i * (i + 25) * 4760**2 * x[-2]
            )
        return x

    central = gaussian(0)
    peak = gaussian(26 * 64 * 56)
    for i in range(4, 81, 2):
        assert q.new_moments(i) == peak[i] + 63 * central[i]
    sig = Counter({0: 1})
    for w in [1] * 64 + [2] * 192:
        sig = Counter({x: sig[x - w] + sig[x + w] for x in range(-448, 449)})
    assert sum(sig.values()) == 2**256
    assert sum(x**4 * n for x, n in sig.items()) == 16 * 129400 * 2**256
    assert F(512 * 224**8, 921**2) * F(201, 200) * F(21, 10000) ** 13 < F(1, 2**60)
    for p in q.GRIDP:
        u = int(q.log_loss(p) * 16)
        assert 0 < u <= 700 and F(201, 200) <= p * F(26161, 24576) ** u
    print(
        "independent Gaussian recurrence, parity distribution and log inequalities",
        39,
        449,
        len(q.GRIDP),
    )


def tariff(i):
    walls(i, q.LIMIT)
    vals = q.wall(i, q.LIMIT)

    def valid(h, x):
        ah = x.numerator**4 * 25000
        bh = x.denominator**4 * 37
        return all(
            ah * y <= bh * d * (k - h) ** 4 for k, (y, d) in enumerate(vals) if y
        )

    for h, t in q.tariff(i):
        assert valid(h, t)
        assert not valid(h, t * F(100001, 100000))
    print(
        "band, lower budgets, perturbed budgets rejected",
        i,
        len(q.tariff(i)),
        len(q.tariff(i)),
    )


def list_check(s, cap):
    l = q.tops(s, cap)
    assert sum(m for v, m in l) == 1 and all(0 <= v <= cap for v, m in l)
    assert all(a >= b for (a, _), (b, _) in pairwise(l))
    result = {}
    total = mass = F()
    bins = iter(l)
    step, weight = next(bins)
    for j in reversed(range(len(q.GRIDP))):
        bound = q.GRIDP[j]
        while mass < bound:
            if weight == 0:
                step, weight = next(bins)
            add = min(weight, bound - mass)
            total += add * step
            mass += add
            weight -= add
        if j == len(q.GRIDP) - 1:
            assert total == bound * cap
        else:
            assert total >= bound * s[j + 1]
    mass = F()
    for v, m in l:
        mass += m
        result[mass] = v
    return result


def area(i, r):
    data = q.joint(r)
    num = list_check([v[int(i >= 2)] for v in data], 41000)
    height = list_check([v[2] - 296 for v in data], 1261)
    cuts = dict(q.tariff(i))
    v, h = 0, 0
    volume = F()
    mass = F()
    for hi, lo in pairwise(sorted(set(num) | set(height) | {0}, reverse=True)):
        v = num.get(hi, v)
        h = height.get(hi, h)
        a = max(t for t in cuts if t <= 296 + h)
        b = min(t for t in cuts if t >= 296 + h)
        d = (
            cuts[a]
            if b == a
            else cuts[a] + (296 + h - a) * (cuts[b] - cuts[a]) / (b - a)
        )
        if v > d:
            mass += hi - lo
            volume += (hi - lo) * F(ceil((v**4 - d**4) * 10**12 / d**4), 10**12)
    assert (volume, mass) == q.integrate(i, r)
    return volume


def full():
    total = F()
    terms = 0
    for i in range(4):
        tariff(i)
        by_band = F()
        for r, n in q.rows(i).items():
            by_band += area(i, r) * n
            terms += 1
        total += by_band * q.M[i] * q.P[i][-1]
    factor = F(5 * 200 * 10**9, 199 * (512 * 10**9 - F(3, 5) * 509958579976))
    assert terms == 17
    raw = q.parity() + F(1, 2**100)
    price = ceil(factor * (F(37, 25000) * total + 512 * 10**9 * raw))
    assert price == 2509
    print(
        "prefix checks, distinct rows by band, fee without projection",
        terms * 2 * len(q.GRIDP),
        terms,
        price,
    )


if __name__ == "__main__":
    geometry()
    moments()
    full()
