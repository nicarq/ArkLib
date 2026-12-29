"""Integrate high planes against the low-plane comparison without independence."""

from fractions import Fraction as Q
from functools import cache
from math import ceil, comb, factorial

from propagate import BITS, STEP, mix, spline, sqrt_up, up

assert __debug__
ROWS = 11
SCALE = 1 << 44
DELTA = STEP // 2
RATE = Q(693148, 10**6)
SPECTRAL = 5000


def exponential_under(x, n):
    return sum(x**i / factorial(i) for i in range(n))


def mask_bound():
    assert exponential_under(RATE, 14) > 2
    t = Q(3, 100)
    ratio = Q(comb(128, 31), 2**98)
    assert 31 * t < 1
    assert 64 * (ratio / (1 - 31 * t)) ** ROWS * 2**160 < exponential_under(
        t * SPECTRAL, 300
    )


def carry(norm):
    assert norm > 0
    trace = Q(85, 4) * 2 * ROWS * 224 * 2 * 31
    op = 85 * SPECTRAL
    offset = norm * norm
    mass = 1 << 162
    events = []
    for j in range(2, 164):
        t = RATE * j
        diagonal = trace + sqrt_up(ceil(4 * op * trace * t)) + 2 * op * t
        cross = sqrt_up(ceil(8 * op * offset * t))
        cap = ceil((diagonal + cross + offset + 448 * 27925) / 42325)
        assert not events or events[-1][0] <= cap
        events.append((cap, 1 << (163 - j)))
    events[-1] = (events[-1][0], events[-1][1] + 1)
    assert sum(w for x, w in events) == mass
    return mass, events


def positive_parts(sample):
    d, law = sample
    n = up(law[-1][0], DELTA)
    roots = [0] * (n + 1)
    i = len(law)
    weight = first = second = 0
    for k in reversed(range(n + 1)):
        t = k * DELTA
        while i and law[i - 1][0] >= t:
            i -= 1
            x, v = law[i]
            weight += v
            first += v * x
            second += v * x * x
        roots[k] = sqrt_up(up((second - 2 * t * first + t * t * weight) * SCALE**2, d))
    assert i == 0 and weight == d and not roots[-1]
    return up(first * SCALE, d), roots


@cache
def compare(norm):
    low, a = positive_parts(mix(ROWS))
    high, b = positive_parts(carry(norm))
    s = []
    for k in range(0, len(a) + len(b) - 1, 2):
        s.append(
            min(
                b[j] + a[k - j]
                for j in range(max(0, k + 1 - len(a)), min(len(b), k + 1))
            )
            ** 2
        )
    assert STEP == 2 * DELTA
    assert STEP * len(s) > mix(ROWS)[1][-1][0] + carry(norm)[1][-1][0]
    return low + high, s


@cache
def price(n, r, tilt, groups, norm):
    mean, hinges = compare(norm)
    pieces = spline(n, r, tilt, groups, STEP * (len(hinges) - 1))
    y, d, _ = pieces[0]
    unit = STEP * SCALE
    value = y * unit**2 + d * unit * mean
    last = 0
    for (_, _, c), moment in zip(pieces, hinges, strict=True):
        assert c >= last
        value += (c - last) * moment
        last = c
    return up(value, unit**2)


def test(g, a, norm, opening):
    product = 1
    for count, n, r in [
        (80, 5, opening),
        (160, 4, opening + 224),
        (32, 5, 224),
        (240, 5, 0),
    ]:
        product *= price(n, r, a, 512 // g, norm) ** count
    bits = int(Q(39, 40) * g * a) + BITS * 512 - (product - 1).bit_length()
    print(
        "group",
        g,
        "tilt",
        a,
        "fixed norm",
        norm,
        "opening",
        opening,
        "bits",
        bits,
        flush=True,
    )
    assert bits >= 146


def check():
    mask_bound()
    test(32, Q(17, 2), 8500, 6750)
    test(64, Q(5), 10500, 6750)
    factor = Q(101, 100) ** 2 * Q(1001, 1000)
    total = (
        Q(1, 2**151)
        + factor
        * (
            Q(1, 2**155)
            + Q(1, 2**160)
            + Q(512, 2**162)
            + Q(1, 2**146)
            + Q(1, 2**148)
            + Q(512, 2**160)
        )
        + Q(39, 40) ** 4096
    )
    print("fraction of 2^-145", float(total * 2**145))
    assert total < Q(1, 2**145)


if __name__ == "__main__":
    check()
