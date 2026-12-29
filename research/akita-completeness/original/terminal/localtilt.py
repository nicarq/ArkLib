from fractions import Fraction as F
from functools import cache
from math import ceil, factorial

from energyS import D, L, pos
from tiltsquare import F4, K_MAX, VM, C, price, relaxed

assert __debug__
THETA = F(".55")
S = F("5.91") / 10**6
RAD = F(".365")
MAX_RADIUS = F("1.72")
ORDER = 72
GRID = 10**8


def up(x, scale=GRID):
    return F(ceil(x * scale), scale)


def radical(y, m=2):
    a = ceil(float(y) ** (1 / m) * GRID) + 1
    while F(a, GRID) ** m < y:
        a += 1
    return F(a, GRID)


def high():
    z = 2 * S / F(".05")
    assert 4 * z * D < 1
    p = z * 128 + z * 2 * L * (1 + 2 * z * D / (1 - 4 * z * D))
    delta = (pos(p) - 1 - z * (128 + 2 * L)) / z
    v = 4 * z * 8 * 67
    h = 77 + delta + 224 * F(".054") ** 2 / F(".04")
    a = F("1.04") + 4 * z * (D + 4 * (pos(v) - 1 - v) / v**2)
    return up(h), up(a)


def radius():
    t = F("5.25") / 7727150
    b = F(5, 8)
    assert t * b * b == C
    base = radical(t) * ((4 + 4 * b + F("1.05") + F(".53")) * 57 + F(".53") * 57)
    means = radical(C) * (2 * 31 * (1 + F(1, 16)) + radical(224) * F(17000, 256))
    assert base + means < F(".96")
    assert base + means + radical(t) * F("1.05") * 855 < MAX_RADIUS
    assert 114 * 682 * F(15, 2) / 256 <= 2280
    total = MAX_RADIUS * (855 * F(257, 256) + 886 * F(17, 16) + 2280)
    assert (2 * radical(C) * total + S * 19209) / THETA < 14
    assert F(3 * 14, ORDER + 1) < F(2, 3)


@cache
def terms(k, v, f):
    t = 2 * radical(C) / THETA
    s = S / THETA
    vx = F(85 * 112 * k, 2 * 65536)
    u = F(257, 256)
    m = F(17, 16)
    corr = 112 * (F(".30") * k + F("1.4") * radical(2 * k)) / 256
    e = 2464 * u * u + v * m * m + vx + 2 * 112 * F(".32") * u * m + 2 * m * corr
    y2 = (F("1.2") * t * t * e, 6 * s * s * 990000)
    result = []
    g = 1
    for n in range(4, ORDER + 1):
        if n % 2 == 0:
            g *= n - 1
        r = n + n % 2
        even = g if r == n else g * n
        a = radical(even, r)
        b = radical(f * 886 ** (n - 4), n)
        slope = t * (a * (u * radical(2464) + radical(vx)) + m * b)
        fixed = s * radical(990000 * 19209 ** (n - 2), n)
        result.append((n, up(slope), up(fixed)))
    return y2, result


def moment(k, v, f, x):
    (a, b), tr = terms(k, v, f)
    y = {2: a * x * x + b}
    dy = {2: 2 * a * x}
    for n, s, t in tr:
        w = (s * x + t) ** (n - 1)
        y[n] = w * (s * x + t)
        dy[n] = n * s * w
    for m in (y, dy):
        m[3] = F(".135") * m[2] + m[4] / F(".54")
        m[ORDER] *= 3

    def add(m, second):
        return sum(
            w * F((2**n - 2 if second else 1), factorial(n)) for n, w in m.items()
        )

    return tuple(add(m, second) for second in (False, True) for m in (y, dy))


def envelope(k, v, f, limit):
    assert RAD < limit <= MAX_RADIUS
    a = price(k, v, f, F(3) / THETA)
    z, dz, g, dg = moment(k, v, f, RAD)
    r, _, b, _ = moment(k, v, f, limit)
    xi, top = radical(g), radical(b)
    fixed = a[0] + a[1] * xi / 2
    cost = a[1] / (2 * xi) + sum(a[i] * top ** (i - 2) for i in range(2, len(a)))
    y = fixed + THETA * 1024 * z + cost * g
    slope = THETA * 1024 * dz + cost * dg
    extra = (fixed + THETA * 1024 * r + cost * b - y - (limit - RAD) * slope) / (
        limit - RAD
    ) ** 2
    assert extra >= 0 and slope > 0
    m = up(slope / (1024 * RAD), 10**5)
    n = up(extra / 512, 10**5) - m
    return up(y + (1024 * RAD * m - slope) * RAD, 1000), m, n


def verify():
    radius()
    h, a = high()
    assert h < F("99.47") and a < F("1.05523")
    print("high", float(h), float(a))
    for v, f in (
        (VM, F4),
        relaxed(24, 60, 5000),
        relaxed(30, 100, 20000),
        relaxed(40, 250, 50000),
    ):
        for k in (1000, K_MAX):
            for limit in (F(".96"), MAX_RADIUS):
                b, m, c = envelope(k, v, f, limit)
                if v == VM:
                    expected = {
                        (1000, F(".96")): ("5.750", ".02850", ".03051"),
                        (1000, MAX_RADIUS): ("5.789", ".02909", ".12552"),
                        (K_MAX, F(".96")): ("7.530", ".04554", ".05417"),
                        (K_MAX, MAX_RADIUS): ("7.716", ".04848", ".26206"),
                    }
                    assert (b, m, c) == tuple(map(F, expected[k, limit]))
                print(v, f, k, float(limit), float(b), float(m), float(c), flush=True)


if __name__ == "__main__":
    verify()
