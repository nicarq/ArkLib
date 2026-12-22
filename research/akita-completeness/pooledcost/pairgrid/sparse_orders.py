from fractions import Fraction as F
from functools import cache
from math import comb

from rowbounds import V, W, code, upper_root
from window_rank import PROFILES

from powers import uniform

MAXIMUM = 4 * max(j for _, _, j in PROFILES)


def exponent(x):
    assert x > 0
    d = x.numerator.bit_length() - x.denominator.bit_length()
    return d + int(x > F(2) ** d)


def multiply(a, b, n):
    return tuple(sum(a[i] * b[j - i] for i in range(j + 1)) for j in range(n + 1))


@cache
def lane_power(k, t, v, excluded=4):
    if not t:
        return (1,) + (0,) * MAXIMUM
    if t > 1:
        return multiply(
            lane_power(k, 1, v, excluded), lane_power(k, t - 1, v, excluded), MAXIMUM
        )
    return tuple(
        sum(
            code(128, v)[i]
            * (k // 2) ** i
            * comb(128 - i, j - i)
            * (k // 2 - excluded) ** (j - i)
            for i in range(1, j + 1)
        )
        for j in range(1, MAXIMUM + 2)
    )


SCALE = 2**24


@cache
def weighted(k, t, excluded=4):
    assert t > 0
    poly = [0] * (MAXIMUM + 1)
    for v in range(128):
        a = lane_power(k, 1, v, excluded)
        b = lane_power(k, 1, v + 1, excluded)
        d = 2 ** max(0, v - 1)
        r = int(upper_root(d, t, SCALE) * SCALE)
        assert r**t >= d * SCALE**t
        for i in range(MAXIMUM + 1):
            assert a[i] >= b[i]
            poly[i] += (a[i] - b[i]) * r
    power = tuple(poly)
    for _ in range(t - 1):
        power = multiply(power, poly, MAXIMUM)
    return power


@cache
def penalty(k, t):
    a, b = (sum(w**t for w in row[:: 16 // k]) for row in (W, V))
    return exponent(a**112 * max(a, b) ** 16)


@cache
def losses(h, k, t, other):
    if not t:
        return []
    base = exponent(coset(h, k))
    direct = 144 + 42 * other if k == 16 else 58
    a = base + min(direct, penalty(k, t))
    out = [(F(2) ** a / SCALE**t, weighted(k, t))]
    if k == 16:
        out.append((F(2) ** (base + direct), lane_power(k, t, 0)))
    return out


@cache
def coset(h, k):
    return uniform(2 * h, k)


@cache
def split_8(u, h):
    assert u > 0
    out = []
    for v in range(0, 128, 4):
        a = lane_power(8, u, v)
        b = lane_power(8, u, v + 4)
        counts = tuple(x - y for x, y in zip(a, b))
        if sum(counts):
            out.append((exponent(coset(h, 8)) + 16 + v + 2, counts))
    return out


def spectrum(length, h, j):
    return through(length, h, 4 * j)


def through(length, h, m):
    lanes = 16 * length
    assert m <= min(lanes, MAXIMUM)
    count = total = 0
    for t in range(m + 1):
        for u in range(m - t + 1):
            if not u + t:
                continue
            assigned = comb(lanes, t) * comb(lanes - t, u)
            remaining = m - t - u
            p = lane_power(16, t, 0)
            q = lane_power(8, u, 0)
            n = sum(multiply(p, q, remaining))
            count += assigned * n
            values = [n]
            for a, r in losses(h, 16, t, u > 0):
                values.append(a * sum(multiply(r, q, remaining)))
            for b, r in losses(h, 8, u, t > 0):
                values.append(b * sum(multiply(p, r, remaining)))
            if u:
                extra = F(5, 4) ** (16 * min(8, t + u - 1))
                costs = []
                for d, r in split_8(u, h):
                    direct = F(2) ** d * extra * sum(multiply(p, r, remaining))
                    choices = [direct]
                    for x, y in losses(h, 16, t, True):
                        choices.append(x * sum(multiply(y, r, remaining)))
                    costs.append(min(choices))
                values.append(sum(costs))
            total += assigned * min(values)
    assert count == sum(comb(128 * lanes, i) * 12**i for i in range(1, m + 1))
    return total


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert F(5, 4) ** 128 < 2**42
    print(
        "slots, masks, moment index, log2 upper bounds for order 16, order 8 and the total spectrum"
    )
    for l0, h0, j0 in PROFILES:
        value = spectrum(l0, h0, j0)
        assert value <= F(2) ** PROFILES[l0, h0, j0]
        print(
            l0, h0, j0, exponent(coset(h0, 16)), exponent(coset(h0, 8)), exponent(value)
        )
