from itertools import product
from math import factorial

from certificate import (
    CYL,
    MASS,
    PROB,
    D,
    F,
    H,
    K,
    M,
    P,
    ceil,
    comb,
    cos_range,
    floor,
    sin_range,
)

assert __debug__


def geometry():
    first = 0
    for n, k, f, c in CYL:

        def rank(T):
            return sum(comb(a, i + 1) for i, a in enumerate(sorted(T)))

        assert len(set(f)) == 31 - k and all(n <= i <= 126 for i in f)
        assert rank(f + tuple(range(k))) == first
        assert rank(f + tuple(range(n - k, n))) == first + c - 1
        assert k >= 2 and n >= k
        assert len(set(f) & {123, 124, 125}) == 0
        assert n <= 123 or n >= 126
        first += c
    assert first == MASS
    assert all(
        abs(a) + abs(b) <= 16
        and (a + b) % 2 == 0
        and a * a + b * b == 2 * (x * x + y * y)
        for x, y in product(range(-8, 8), repeat=2)
        for a, b in [(x + y, y - x)]
    )
    assert all(
        ((-528 <= i <= 495) == (-16 <= (i - ((i + 16) % 32 - 16)) // 32 <= 15))
        for i in range(-5952, 5953)
    )
    print("colex count, cylinders", first, len(CYL))


def exp_bound(x):
    s = u = F(1)
    for i in range(1, 81):
        u *= x / i
        s += u
    assert abs(x) < 10
    return s + max(F(0), u * x / (81 - x))


def ratio():
    w = [F(31, 126)] * 123 + [F(31, 126) - F(23, 1000)] * 3 + [F(135, 1000), 0]
    assert D == 128 * PROB - sum(w)
    vals = [F(0)] * 64
    h = F(0)
    for n, k, f, c in CYL:
        one = F(63, 50)
        assert k >= 2
        alt = one**31
        if n >= 104:
            assert F(3, 4) * (n - 2 - 2 * (k - 2)) >= k - 1
            alt = one ** (31 - k) * (1 + F(13 * (128 - n), 50 * n)) ** k
        h += c * alt
        for i in range(64):
            if 93 * 50 * (k - 1) < 22 * 63 * (n - k):
                v = one**31
            else:
                delta = [(F(k, n) if j < n else int(j in f)) - w[j] for j in range(128)]
                t = sum(max(0, x) for x in delta[:121]) + sum(
                    delta[121 + j] for j in range(6) if i >> j & 1
                )
                v = exp_bound(F(13, 50) * t)
            vals[i] += c * v
    r = max(vals) / MASS
    assert r**12 <= F(K, P) <= F(1000219048406, 10**12)
    assert (h / MASS) ** 12 <= F(H, P) <= F(13311130048264839, 10**15)
    assert PROB / 2 - 2 * D / 128 > 0
    print(
        "independent K upper scaled by 10^15",
        ceil(r**12 * 10**15),
        "H",
        ceil((h / MASS) ** 12 * 10**15),
    )


def trig():
    def atan(x):
        a = sum(F((-1) ** i, (2 * i + 1) * x ** (2 * i + 1)) for i in range(40))
        return a, a + F(1, 81 * x**81)

    x, y = atan(5)
    a, b = atan(239)
    Q = 10**40
    d = floor((16 * x - 4 * b) * Q)
    assert 16 * y - 4 * a <= F(d + 1, Q)
    for j in range(1, 256):
        t = F(d * j, 512 * Q)
        u = sum((-1) ** i * t ** (2 * i) / factorial(2 * i) for i in range(21))
        err = t**41 / factorial(41) + F(1, Q)
        l, h = cos_range(j)
        assert F(l, P) <= u - err and u + err <= F(h, P)
    for j in range(M):
        x = cos_range(j)
        assert x == cos_range(-j)
        assert x == tuple(-v for v in reversed(cos_range(j + 512)))
        assert sin_range(j) == cos_range(256 - j)
    print("all roots enclosed by independent Taylor check")


def cubic(thresholds, lower):
    n = 341
    s = [((2 * j - n) * 6, comb(n, j)) for j in range(n + 1)]
    total = F(0)
    for x in thresholds:
        l, r = F(1, x), F(1)
        for _ in range(48):
            u = (l + r) / 2
            d = sum(w * (y - x) * max(0, 1 + (y - x) * u) ** 2 for y, w in s)
            if d <= 0:
                l = u
            else:
                r = u
        d, p = 0, 0
        for y, w in s:
            t = max(0, 1 + (y - x) * l)
            d += 3 * w * (y - x) * t * t
            p += w * t**3
        assert d <= 0
        total += F(65536, 2**n) * (p + (r - l) * d)
    assert F(lower, 10**10) < total
    print("cubic lower scaled by 10^10", floor(total * 10**10))


geometry()
ratio()
trig()
cubic((496, 529), 11763909270)
cubic((498, 534), 10523666817)
