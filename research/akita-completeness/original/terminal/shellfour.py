from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb

from shellfit import positive
from shellgram import blocks, roots, total
from shelltilt import certify

assert __debug__
poly = (
    -2852510339104278738917920430096384,
    98292826217982301773184037759746048,
    -1190022567813430322806662752469254144,
    6321417641731185635114715183558164480,
    -17859684889786656760204933581152190464,
    30161992383214565926409442524405956608,
    -33179587909925094737027784736501661696,
    25256023920766374337303608043396661248,
    -13882700311827264262860391647813828608,
    5682503572569565484373780258682306560,
    -1771566455441495417650101714719604736,
    427755263494175293815544566977134592,
    -80986671488924117278582966753165312,
    12128965534558937364910629334286336,
    -1445025908095805264503602707169280,
    137314500593310756145052824633344,
    -10402579125908511713736490221568,
    625779787373351396384515817472,
    -29646229767830948434218582016,
    1090752638051389933793312768,
    -30482406092297689699975168,
    624508787369266814910464,
    -8836219500686701756416,
    77087347166511333376,
    -312232902310173632,
)
base = 10**35
limit = len(poly) - 1
p = F(31, 128)
a = p * F(30, 127)
v = a / p**2
K = F("12.25")
eps = F(".005") / F(".9927") + F(".000265")


def fits(r, h):
    return all(-x <= z <= y for x, y, z in zip(r[1::2], r[::2], h, strict=True)) or all(
        -x <= -z <= y for x, y, z in zip(r[1::2], r[::2], h, strict=True)
    )


@cache
def moments(n, tests):
    if not any(n):
        return (1,)
    out = [0] * min(32, 1 + sum(n) // 2)
    b = blocks(n)
    for h in ((0, 0, 0), *tests):
        for r, cs in b.get(h, ()):
            q = moments(r, tuple(t for t in tests if fits(r, t)))
            for j, x in enumerate(cs, 1):
                for i, y in enumerate(q[: len(out) - j] if j < len(out) else ()):
                    out[i + j] += x * y
    return tuple(out)


@cache
def insert(n, tests):
    return sum(b * comb(128 - j, 31 - j) for j, b in enumerate(moments(n, tests)))


def entry(i, j):
    tests = []
    for k, h in product(range(-1, 2), repeat=2):
        g = 128 - (k * i + h * j + 128) % 256
        if (g, k, h) > (0, 0, 0) and abs(g) <= limit:
            tests.append((g, k, h))

    def term(k):
        keep = tuple(t for t in tests if abs(t[0]) <= k)
        return insert((k, k, 1, 1, 1, 1), keep)

    return sum(x * term(k) * 31 ** (limit - k) for k, x in enumerate(poly))


def radial():
    positive([-F(x, base) for x in poly], F("5.452"))
    square = [0] * (2 * limit + 1)
    for i, u in enumerate(poly):
        for j, t in enumerate(poly):
            square[i + j] += u * t
    norm = sum(
        x * insert((k, k, 0, 0, 0, 0), ()) * 31 ** (2 * limit - k)
        for k, x in enumerate(square)
    )
    assert F(norm, total * base**2 * 31 ** (2 * limit)) < F("2.388")
    mat = [[entry(i, j) for j in roots] for i in roots]
    assert all(mat[i][j] == mat[j][i] for i, j in product(range(64), repeat=2))
    den = base * total * 31 ** (limit + 2) * v
    r = [sum(row) for row in mat]
    u = sum(r)
    assert (4096 * mat[0][0] - 128 * r[0] + u) >= F("2.486") * den * 64 * 63
    R = [64 * x - y for x, y in zip(mat[0][1:], r[1:], strict=True)]
    assert (
        sum((63 * x - sum(R)) ** 2 for x in R) < F(".0002") ** 2 * den**2 * 63**3 * 64
    )
    b = [x - y for x, y in zip(r, mat[0], strict=True)]
    s = sum(b[1:])
    for i in range(1, 64):
        assert (
            sum(abs(63**2 * mat[i][j] - 63 * (b[i] + b[j]) + s) for j in range(1, 64))
            < F(".042") * den * 63**2
        )


def diagonal():
    A3 = a * F(29, 126)
    A4 = A3 * F(28, 125)
    A = (12 * A4 + (48 * (A3 - 3 * A4) + 8 * (a - 6 * A3 + 9 * A4)) / 128) / (4 * a * a)
    B = 6 * A4 / (a * a)
    assert F("2.85") > A and F("5.408") > B
    for j in range(10000):
        s = F(j, 10000)
        x = s + F(1, 10000)
        y = x * F(63, 64)
        M = A + B * min(y, y * y + (1 - s * F(63, 64)) ** 2)
        loss = 2 * s * (F("2.486") * s - F(".042") * (1 - s) - F(".0002"))
        assert M - loss + F("2.388") * x * x < F("5.51")
    assert F("2.388") * F(".2885") / 64 < F(".104") ** 2
    assert F("5.51") < F("2.348") ** 2
    assert (F("2.348") - F(".372") + F(".104")) ** 2 < 11 * F(".628") ** 2


def mixed():
    alpha = F(".7115")
    nu = F("1.111")
    w = F("4.334")
    assert F(63, 64) * v + F(".15") < nu
    assert 3 * v * (1 + nu) / alpha + (p - 3 * a) / (alpha**2 * p**3 * 128) < 9
    assert 10 * nu < (w - 1) ** 2
    assert 6 * nu / (w - 1) < 6 - 3 * nu
    for j in range(1000):
        x = F(j, 1000)
        M = 11 - 4 * x * x
        L = 6 * (w + nu * (x + F(1, 1000)))
        assert max(0, L - 2 * K) ** 2 < 4 * (K - 9) * (K - M)


def loss():
    d = F(".235")
    j = F("3.44")
    assert (
        3 * j * j - K - (1 + j * j) * d * (2 * j - d)
        > eps * F("4.849") * j * j * (j - d) ** 2
    )
    j = F("2.92")
    t = F(".00225")
    b = F("5.39")
    poly = [d, -1]
    for a0, a1 in [(j, 1), (j, 1), (2 * j - d, -1)]:
        poly = [a0 * x + a1 * y for x, y in zip(poly + [0], [0] + poly, strict=True)]
    poly = [x * t for x in poly]
    poly[0] += b + d
    poly[1] -= 1
    positive(poly, 20)
    assert 1 + t * (20 + j) ** 2 * (2 * j - d - 20) < 0
    u = F(".115")
    assert (
        b * eps
        + t * (K - 3 * j * j)
        + (2 * t * j * (1 + j * j) - u) ** 2 / (4 * t * (1 + j * j))
        < 0
    )


if __name__ == "__main__":
    mixed()
    diagonal()
    loss()
    radial()
    certify(shortfall=True)
    print("fourth", float(K), "shortfall", 0.115)
