from fractions import Fraction as F
from functools import cache
from math import comb, isqrt

Q = 1 << 32
q = Q - 99
order = 12
P, C, H = (
    F(2358558432389, 640608524232275),
    F(473600000000, 76873022907873),
    F(3, 1030124260072),
)
bands = [
    (
        (-14952001527, 114127452044, 15042460219, 1007761968, 32328084),
        (-8781708747, 100714448348, 23325261187),
        2547528806064564000000000000,
        F(336818195, 46095619198),
    ),
    (
        (-7233406665, 59505508419, 7260410543, 458190698, 21983534),
        (-4173029485, 52882596293, 11303119721),
        1321732590367014000000000000,
        F(87289022, 23047809599),
    ),
    (
        (-8711642457, 56055983181, 8711112934, 707806167, 34233712),
        (-3974431702, 45805288080, 14966637159),
        2047938196172652000000000000,
        F(84296800, 23047809599),
    ),
    (
        (-8472656759, 54080190891, 8468750757, 692213209, 34361309),
        (-3808944899, 43991831344, 14619972962),
        2022607656776889000000000000,
        F(162804297, 46095619198),
    ),
]
den = 264738989816816647438878444889
SQUARE = (
    F(667489, 160000000000),
    F(-275329, 8000000000),
    F(-1324351, 1600000000),
    F(487, 62500),
    F(631, 20000),
    F(-11, 25),
    1,
)
ERROR = (
    1768900,
    2678620,
    -9870671,
    -10411848,
    18872920,
    9794676,
    -11007684,
    -3317608,
    2669188,
    441128,
    -273996,
    -19600,
    10000,
)


def sqrt_bound(a):
    scale = 1 << 40
    v = F(1 + isqrt((a.numerator * scale**2) // a.denominator), scale)
    assert v * v >= a
    return v


@cache
def moment(r):
    return F(Q, 16 * q) * sum(abs(F(j * j) - F(43, 2)) ** r for j in range(-8, 8))


@cache
def word_l2(r):
    return sqrt_bound(moment(2 * r))


def pair_moment(r):
    if not r:
        return 1
    if r == 1:
        return 4 * F(99, q) * F(85, 2)
    return 2**r * (
        2 * moment(r)
        + sum(comb(r, i) * word_l2(i) * word_l2(r - i) for i in range(1, r))
    )


@cache
def products():
    high = [pair_moment(i) / F(400**i) for i in range(order + 1)]
    mixed = [v * F(1 + 2**i, 2 ** (i + 1)) for i, v in enumerate(high)]
    out = [1] + [0] * order
    for row in [high] * 32 + [mixed] * 32:
        out = [
            sum(comb(i, j) * row[j] * out[i - j] for j in range(i + 1))
            for i in range(order + 1)
        ]
    return out


def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


def mass(band):
    a, b, num, w = bands[band]
    scale = 8 * H / (1000 * w)
    out = [P] + [0] * order

    def add(values, coefficient):
        for i, x in enumerate(values):
            out[i] += coefficient * x

    v = [scale * abs(x) for x in a]
    u = [scale * abs(x) for x in b]
    add(v, C)
    add(mul(v, v), F(4, 3) * C)
    power = [1]
    for x in SQUARE:
        add(power, F(9, 5) * abs(x))
        power = mul(power, u)
    add(list(map(abs, ERROR)), 7 * scale * F(num, den))
    return sum(a * b for a, b in zip(out, products(), strict=True))


if __name__ == "__main__":
    assert sum(F(j * j) - F(43, 2) for j in range(-8, 8)) == 0
    for i in range(4):
        result = mass(i)
        assert result < 24
        print("band", i, "per sign upper rounded up to 1e-6", -(-result * 10**6 // 1))
    assert 48 * 10 * F(251, 250) < 2**9
    print("two signs combined below 48, 2^-40 bias costs below 2^-31")
