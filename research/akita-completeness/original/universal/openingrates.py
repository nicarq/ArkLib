from functools import cache
from math import ceil

from rawlinear import F, eta, ex, logup, q

assert __debug__
scale = 10**44
density = 2048
multiplier = ceil(scale * ex(F(1, density)))
powers = [scale]
weight = F(".29376") / 32
fraction = F(".932")


def lookup(j):
    assert 0 <= j <= density * 256
    while len(powers) <= j:
        powers.append(-(-powers[-1] * multiplier // scale))
    return powers[j]


def distribution(sites):
    row = [1]
    for _ in range(32):
        out = [0] * (max(sites) + len(row))
        for j, k in enumerate(row):
            for s in sites:
                out[j + s] += k
        row = out
    assert sum(row) == 2**128
    return row


def square_counts():
    out = [0] * 257
    for j, k in enumerate(distribution(range(16))):
        out[abs(j - 256)] += k
    return out


square = square_counts()
digits = distribution([i * i for i in range(-8, 8)])


def joint_counts():
    c = {}
    i = 256
    j = 2048
    u = square[i]
    v = digits[j]
    while True:
        if not u:
            i -= 1
            if i < 0:
                break
            u = square[i]
        elif not v:
            j -= 1
            v = digits[j]
        else:
            k = min(u, v)
            key = (i, (j + 7) // 8)
            c[key] = c.get(key, 0) + k
            u -= k
            v -= k
    assert sum(c.values()) == 2**128
    return tuple((a, b, w) for (a, b), w in c.items())


joint = joint_counts()


@cache
def uniform(t):
    a = t * density / 1024
    return F(
        sum(
            k * lookup(-(-a.numerator * i * i // a.denominator))
            for i, k in enumerate(square)
        ),
        scale * 2**128,
    )


@cache
def simple(t, pair):
    bad = F(lookup(ceil(t * 64 * density)), scale * q**4)
    price = eta**4 * uniform(t) + 11 * bad
    if pair:
        first = uniform(fraction * t)
        second = uniform((1 - fraction) * t)
        price = min(
            price, eta**4 * first + 2 * eta**8 * first * (second - 1) + 33 * bad
        )
    return logup(price)


def shared(n, r, v, early, raw, partial):
    A = (n - 1) * early
    total = A + 2 * raw + partial
    assert r * total < A
    pair = n >= 46 and v * total <= 71 * early * (1 - r * total / A)
    return simple(v * total * weight, pair)


def phase(n, x):
    return simple(67 * x * weight, n >= 46)


def cap(n):
    return 3170000000 - 45840000 * (65 - n)


@cache
def adaptive(v, t, p, x, r, n):
    assert (n - 1) * t / (v + r) >= 67 * r * x
    a = p / ((1 + p) * cap(n))
    f0 = 1 - a * 96000000
    slope = a * (n + 2) * 51381000 / 256
    assert f0 > 256 * slope

    def coefficient(j):
        f = f0 - j * slope
        return (
            weight
            * (
                (n - 1) * t / (v * f + r)
                + 2 * t / (v * f)
                + t / (v * f + F(43, 64) * r)
                - 67 * r * x
            )
            / v
        )

    factors = [coefficient(j) * density / 1024 for j in range(257)]
    total = 0
    for i, j, k in joint:
        a = factors[j]
        total += k * lookup(-(-a.numerator * i * i // a.denominator))
    bad = F(lookup(ceil(factors[256] * 256**2)), scale * q**4)
    return logup(eta**4 * F(total, scale * 2**128) + 44 * bad)


if __name__ == "__main__":
    assert (43 * 32 + 5 * 128) * 22500 * 2 <= 96000000
    assert 112 * 224 * 32 * 64 <= 51381000
    assert sum(k * j**2 for j, k in enumerate(square)) >= 16 * 2**128
    assert sum(k * j for j, k in enumerate(digits)) >= 16 * 2**128
    assert F(".068") * 71 * F(".29376") < 984 * F(".001448")
    print(len(joint), float(shared(65, F(".32"), F(".68"), F(2), F(3), F("2.5"))))
