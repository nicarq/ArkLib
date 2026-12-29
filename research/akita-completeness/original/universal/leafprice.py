from fractions import Fraction as Q
from functools import cache
from math import factorial

from coverprice import cover
from lag import ONE, UNIT, F, exp2up, high, knots, parity, up
from maskgrade import grades, six
from packlaw import checks, stacked
from spectralbill import TABLE, C, counts, quantile
from tiles import square_cdf

assert __debug__ and F == UNIT == 10**9

schedule = (
    (26, 78, 465, 190),
    (45, 73, 480, 195),
    (60, 67, 505, 205),
    (70, 51, 470, 200),
    (80, 47, 460, 200),
    (90, 44, 455, 200),
    (100, 40, 450, 200),
    (110, 37, 445, 195),
    (120, 34, 440, 190),
    (130, 31, 435, 190),
    (140, 29, 430, 185),
    (150, 27, 420, 180),
)
modes = ((7, 2200), (5, 2550), (3, 2800), (1, 2950))


def bit(b):
    return Q(1, 2**b)


def checks_common():
    q = 2**32 - 99
    eta = Q(2**32, q)
    assert eta ** (45 * 2048) < Q(101, 100)
    assert eta ** (128 * 300) < Q(1001, 1000)
    assert square_cdf(1)[2999] * 2**17 < 2**512
    assert (1 - bit(17)) ** 2400 > Q(1001, 1030)
    budget, options = cover()
    assert budget == 7460000 and options[0] == (0, 104) and options[-1][1] == 287
    assert len(TABLE) == 2863 and C[-1] == TABLE[-1] == 512 * UNIT
    assert max(u - C[min(i + 120, len(C) - 1)] for i, u in enumerate(TABLE)) <= 50000
    for n in (4, 5):
        assert 2 ** (512 * n) - sum(counts(n)) <= 2 ** (512 * n - 160)
        assert len(counts(n)) == 1 + up(quantile(n), 50)
    return 30 * (Q(144 * 81**2, q**8) + 24 * factorial(10) * eta**40 * bit(175))


@cache
def image_curve(n, m, t):
    weights = counts(n)
    rate = m * Q(t, 100)
    z = [exp2up(rate * Q(x, UNIT)) for x in C]
    assert len(z) >= 1880 + len(weights)

    def price(i):
        total = sum(
            a * b for a, b in zip(weights, z[i : i + len(weights)], strict=True)
        )
        return up(high(total, ONE << (512 * n)) * rate.denominator, rate.numerator)

    d = [price(i) for i in range(1880)]
    assert d == sorted(d) and min(d) >= 0
    return d


def absorb(d, k, h):
    budget, options = cover()
    direct = up(k * UNIT, 8 * 100)
    penalties = [(u, s * k * UNIT // (100 * budget)) for s, u in options]

    def value(i):
        return max(d[i + u] - p for u, p in penalties) + direct if k else d[i]

    return [value(i + up(h, 50)) for i in range(1460)]


def exponent(m, height, b, t, p, q, pl=16, image=image_curve):
    low = Q(pl, 100)
    middle = 1 - low
    assert 0 < low <= middle
    beta = Q(t, 100)
    tilt = beta * Q(512, 511) / middle
    g, r = grades[b], six[b]
    step, atoms, den = stacked(g[-1], r[-1], g[-2], r[-2], *checks[b])
    assert step == 1 and max(i for i, _ in atoms) <= 28672

    @cache
    def curve(n, k):
        d = absorb(image(n, m, t), k, height)
        z = [exp2up(tilt * Q(x, UNIT)) for x in d]
        return knots(z)

    def price(n, k, extra):
        c = curve(n, k)

        def at(x, i):
            j, u = divmod(x, 50)
            a, d, e = c[i + j + extra]
            return a * 2500 + d * u * 50 + e * u * u

        def after_middle(i):
            total = sum(w * at(x, i) for x, w in atoms)
            return exp2up(Q(high(total, ONE * den * 2500), F) * middle / low)

        y = sum(w * after_middle(i) for i, w in parity())
        return Q(high(y, ONE << 928), F) * low * Q(511, 512)

    return beta * 512 * Q(97495, 100000) - (
        80 * price(5, p, 0)
        + 160 * price(4, q, 5)
        + 32 * price(5, 0, 5)
        + 240 * price(5, 0, 0)
    )


def main():
    opening = checks_common()
    total = Q(0)
    for m, h in modes:
        previous = 0
        mass = Q(0)
        for b, t, p, q in schedule:
            rate = exponent(m, h, b, t, p, q)
            assert rate >= 0 and previous < b
            print(m, h, b, rate // 1, round(float(rate), 4), flush=True)
            mass += min(1, 15 * bit(previous)) * bit(rate // 1)
            previous = b
        print(m, h, "grade cost / 2^-136", float(mass * 2**136), flush=True)
        total += mass
    assert previous == 150
    residual = 15 * bit(previous) + 64 * bit(151)
    image = Q(1001, 1000) * bit(148) + Q(103, 100) * 512 * bit(160)
    middle = Q(103, 100) * Q(101, 100) * total
    selection = Q(101, 100)
    result = selection * (middle + image + opening + residual + 512 * bit(161))
    result += Q(39, 40) ** 4096
    print("fraction of 2^-136", float(result * 2**136), flush=True)
    assert result < Q(2, 100) * bit(136)


if __name__ == "__main__":
    main()
