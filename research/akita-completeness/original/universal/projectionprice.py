from fractions import Fraction as Q
from functools import cache, partial

import leafprice as base
from coverprice import TWO, soft
from leafprice import ONE, TABLE, UNIT, C, F, bit, counts, exp2up, high, up

assert __debug__ and F == UNIT == 10**9

short = (
    (18, 64, 450, 190),
    (35, 61, 440, 195),
    (45, 59, 455, 200),
    (60, 53, 460, 210),
) + base.schedule[3:]
modes = (
    (1, 1, 2200, short),
    (2, 3, 2200, short),
    (2, 2, 2450, base.schedule),
    (3, 3, 2500, base.schedule),
)
sizes = (0, 2600, 2450, 2450)


@cache
def major(cost, stop):
    lines = []
    for j in range(stop + 1):
        lo, hi = max(0, j - 7), j + 7
        slope = up(cost[hi + 1] - cost[lo + 1], hi - lo)
        assert slope >= 0
        lines.append((cost[j + 1] - slope * j, slope))
    out = [max(a + b * i for a, b in lines) for i in range(3100)]
    assert (
        min(out[i + 1] - 2 * out[i] + out[i - 1] for i in range(1, len(out) - 1)) >= 0
    )
    assert min(out[i] - cost[i + 1] for i in range(stop + 1)) >= 0
    return out


def upper_tail(weights, budget):
    z = [0] * len(weights)
    for i in range(len(z) - 1, -1, -1):
        z[i] = min(budget, weights[i])
        budget -= z[i]
    assert budget == 0
    return z


@cache
def projected_curve(r, n, m, t):
    weights = counts(r)
    assert sum(i * w for i, w in enumerate(weights)) >= 96 * r * sum(weights)
    rate = m * Q(t, 100)

    def curve(cost):
        return [exp2up(rate * Q(x, UNIT)) for x in major(tuple(cost), sizes[r])]

    good = curve(soft if r < 3 else C)
    cuts = [up(i * n, r) for i in range(len(weights))]
    assert 1147 + 5 + 50 + 287 + cuts[-1] <= sizes[r]
    assert len(good) >= 1880 + cuts[-1]
    tail = []
    if r < 3:
        bad = curve(TABLE if r == 1 else TWO)
        atoms = upper_tail(weights, 1 << (512 * r - (42 if r == 1 else 90)))
        assert sum(i * w for i, w in enumerate(atoms)) >= 96 * r * sum(atoms)
        tail = [(i, j) for i, j in zip(cuts, atoms, strict=True) if j]

    def price(i):
        total = sum(a * good[i + j] for a, j in zip(weights, cuts, strict=True))
        total += sum(a * bad[i + j] for j, a in tail)
        return up(high(total, ONE << (512 * r)) * rate.denominator, rate.numerator)

    d = [price(i) for i in range(1880)]
    assert d == sorted(d) and min(d) >= 0
    for i in range(1500):
        assert TABLE[i + 96 * n - 120] <= d[i] + 50000
        assert C[i + 96 * n] <= d[i] + 50000
    return d


def main():
    opening = base.checks_common()
    total = Q(0)
    for r, m, h, schedule in modes:
        image = partial(projected_curve, r)
        previous = 0
        mass = Q(0)
        for b, t, p, q in schedule:
            rate = base.exponent(m, h, b, t, p, q, pl=10, image=image)
            assert rate >= 0 and previous < b
            print(r, m, h, b, rate // 1, round(float(rate), 4), flush=True)
            mass += min(1, 15 * bit(previous)) * bit(rate // 1)
            previous = b
        print(r, m, h, "grade cost / 2^-136", float(mass * 2**136), flush=True)
        total += mass
    assert previous == 150
    residual = 15 * bit(previous) + 64 * bit(151)
    density = Q(1001, 1000)
    image = density * (bit(148) + bit(151) + 512 * 11 * bit(160))
    middle = density * Q(101, 100) * total
    result = Q(101, 100) * (middle + image + opening + residual + 512 * bit(161))
    result += Q(39, 40) ** 4096
    print("fraction of 2^-136", float(result * 2**136), flush=True)
    assert result < Q(20, 1000) * bit(136)


if __name__ == "__main__":
    main()
