import law
from erasure4 import conv, val
from grid4 import F, smooth
from tail3 import Q, bigexp, comb, log, q

from terminal import density, explow

assert __debug__


def masks(t, db):
    from collections import defaultdict

    result = [0] * 6
    for init in range(27):
        v = {(init, 0, 0): 1}
        for j in range(64):
            nxt = defaultdict(int)
            for (s, l, k), x in v.items():
                for d in range(min(2, 31 - l) + 1):
                    w = 3 * s + d
                    hit = w == t or (db and w == 2 * t)
                    nxt[w % 27, l + d, min(5, k + hit)] += x * (1 + (d == 1))
            v = nxt
        for k in range(6):
            result[k] += v.get((init, 31, k), 0)
    assert sum(result) == comb(128, 31)
    z = conv(result, result)
    return [min(1, F(x, 2**392)) for x in conv(z, z)]


def scale(x):
    return float(x * bigexp(96) / Q)


def rank():
    assert density ** (128 * 306) * 4096 < 4100
    assert F(638, 1000) ** 31 * 16 < F(1, 10000)
    atom = [1] + [F(x, 1000) for x in [876, 835, 798, 768]]
    for n in range(1, 5):
        for w in range(n + 1):
            assert val(n, w) + F(1, 10000) < atom[n]
    ordinary = high = 0
    for t in [1, 3]:
        a = masks(t, False)
        b = masks(t, True)
        ordinary += 2 * b[0]
        for i in range(10):
            k = min(4, (i - i // 4 + 1) // 2)
            high += 2 * (a[i] if i < 9 else 1) * min(1, 128 * 64 * atom[k] ** 126)
    print(
        "support",
        float(ordinary),
        scale(F(4100 * 129, q) * ordinary),
        scale(F(4100, q) * high),
    )
    base = F(1, 16**4)
    span = 2 * base**16
    root = 64 * 2 * 14 * F(1, q * (q - 2))
    pre = 2 * base**12
    residual = F(3 * 31, 256)
    affine = F(128, 1) * residual**126
    fixed = F(114, 1) * residual**112
    bad = (
        4100
        * (
            8 * span
            + 64 * (pre + affine / q + 2 * fixed / (q - 2))
            + F(14 * 64 * 2, q) * base**62
            + (F(1, q) + F(128, q - 2)) * ordinary
            + high / q
        )
        + root
        + F(4 * comb(8, 2), q**2)
    )
    print("rank total", scale(bad))
    return bad


def regular():
    c = F(1, 2**7)
    rec = law.rec((1,) * 64, 1, 7)
    err = F(21, q)
    bias = (
        F(q - 1, q - 2) ** 7 * rec
        + err * (128 * F(1, q - 2) / (c - F(1, 16**4)) + F(112, q - 2) + F(2, 16**64))
        + F(1, 2 ** (3 * 127))
    )
    print("bias", -log(float(bias)) / log(2))
    assert bias < F(1, 2**235)


def power(v, m, n):
    y = [1] + [0] * m

    def cv(a, b):
        return [
            sum(comb(k, i) * a[i] * b[k - i] for i in range(k + 1))
            for k in range(m + 1)
        ]

    while n:
        if n % 2:
            y = cv(y, v)
        n //= 2
        if n:
            v = cv(v, v)
    return y


def raw(m):
    z = power(
        [sum((2 * i * i - 683) ** k for i in range(-32, 32)) for k in range(m + 1)],
        m,
        40,
    )
    return [F(i, 64**40 * 2**j) for j, i in enumerate(z)]


def smoothmom(m):
    t = [1, 0] + [560000 * 4050 ** (k - 2) for k in range(2, m + 1)]
    a = power(t, m, 112)
    b = power([i * 2**k for k, i in enumerate(t)], m, 336)
    return [
        F(8, 7) ** k * sum(comb(k, i) * a[i] * b[k - i] for i in range(k + 1))
        for k in range(m + 1)
    ]


def rate(y):
    return max(
        F(0),
        *(
            F(x) - F(s, 10**6) * (y - 1700000)
            for s, x in [(80, "96.99"), (60, "86.53"), (40, "64.25")]
        ),
    )


def tails():
    sm = smoothmom(62)
    rm = raw(22)
    a = b = 0
    for x in range(2040000, 3310000, 10000):
        h = rate(x + 10000)
        cost = F(Q, explow(h)) if h else F(1)
        a += (
            cost
            * 4100
            * min(
                (sm[m] + F((896 * 4900) ** m, 2**235)) / (x - 896 * 1830) ** m
                for m in range(32, 63, 2)
            )
        )
        b += (
            cost
            * F(912, q)
            * min(
                (density**8 * rm[m] + F(8 * (8 * 38000) ** m, q))
                / (F(8 * x, 896) - 8 * F(3423, 2)) ** m
                for m in range(2, 23, 2)
            )
        )
    assert h == 0
    print("tails", scale(a), scale(b))
    return a + b


if __name__ == "__main__":
    smooth()
    regular()
    r = rank()
    t = tails()
    cost = r + t + F(Q, explow(F("96.99"))) + F(1, 2**142) + F(1, 2**372)
    print("total", scale(cost))
    assert cost * bigexp(96) < Q
