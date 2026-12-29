from fractions import Fraction as F
from math import comb

from certificate import P, exp_up
from earlier import abs_hat

assert __debug__
GRADES = [
    (0, 1075, 60, 22, 21),
    (3, 1067, 70, 27, 24),
    (5, 1062, 75, 29, 25),
    (8, 1055, 83, 32, 28),
    (10, 1051, 88, 34, 29),
    (12, 1047, 93, 36, 31),
    (15, 1042, 99, 39, 33),
    (20, 1033, 109, 43, 36),
    (25, 1025, 119, 47, 38),
    (30, 1018, 127, 50, 41),
    (32, 1016, 131, 51, 42),
    (35, 1012, 136, 53, 43),
    (40, 1005, 144, 56, 45),
    (45, 999, 151, 58, 47),
    (50, 993, 158, 61, 49),
    (60, 982, 172, 66, 52),
    (80, 963, 197, 74, 58),
    (100, 945, 221, 82, 62),
    (120, 929, 242, 89, 67),
    (150, 906, 272, 98, 72),
    (180, 886, 300, 107, 77),
]


def alpha(d, b, i):
    return F(153, 100000) * (d - (i - 1) * b)


def upper(x):
    return F(exp_up(F(x)), P)


def weights(i):
    return [
        10 if d <= 7 or i in (1, 2) else 9 if d == 8 else 0
        for d in [(i + j) % 11 for j in range(8)]
        for _ in range(16)
    ]


def sites(i):
    return [int((i + j // 16) % 11 < 9) for j in range(128)]


def contraction():
    assert all(
        F(1, 8 ** (r + 2)) <= F(21, 1000) * F(7, 10) ** r * F(3, 4) for r in range(8)
    )
    for i in range(1, 129):
        f = abs_hat([1] * 8, i)
        g = max(f, F(72, 100))
        cost = F(153, 100000) * min(196, i * i)
        assert (1 + 7 * g) / 8 * upper(cost * F(9, 10)) < 1
        assert (21 + 979 * g) / 1000 * upper(cost) < 1
        if i >= 22:
            assert (1 + 7 * f) / 8 * upper(F(76, 100)) < 1
        if i % 16 == 0:
            assert (1 + 7 * f) / 8 < F(7, 10)
    assert 16**8 * F(7, 10) ** 600 < F(1, 2**200)


def grade_check():
    all_weights = [v for i in range(11) for v in weights(i)] * 4
    assert all_weights.count(0) == 960 and all_weights.count(9) == 384
    assert all_weights.count(10) == 4288
    a = F(246, 1000)
    for g, d, b, x, y in GRADES:
        t = F(x, 100)
        h = F(y, 100)
        c = (upper(h) + upper(-h)) / 2
        diagonal = (
            upper(-t) ** (1364 - d)
            * (1 + a * (upper(t) - 1)) ** 960
            * (1 + a * (upper(t / 10) - 1)) ** 384
        )
        cross = upper(-h) ** b * (1 + a * a * (c * c - 1)) ** 2336
        assert diagonal * 2 ** (g + 7) < 1
        assert cross * 2 ** (g + 9) < 1
        r = 4 if g <= 45 else 2 if g <= 120 else 1
        gamma = alpha(d, b, r)
        assert (
            43**r * upper((F(258, 10) - gamma * 196 / r) / 256) ** 256
            + 256**r * upper((F(258, 10) - 76) / 256) ** 256
            < 1
        )
        print(g, d, b, *[float(alpha(d, b, i)) for i in range(1, r + 1)])


def pivot(i):
    v = 0
    for begin in range(2):
        t = [[0] * 32 for _ in range(2)]
        t[begin][0] = 1
        for live in sites(i):
            y = [[0] * 32 for _ in range(2)]
            for k in range(32):
                y[0][k] = 8 * (t[0][k] + t[1][k])
                if k:
                    y[1][k] = (5 if live else 8) * t[0][k - 1] + 8 * t[1][k - 1]
            t = y
        v += t[begin][31]
    return F(v, 8**128 * 2**98)


def high():
    risk = 4**100
    for i in range(11):
        risk *= pivot(i) ** 4
    print("high", float(risk))
    assert risk * 8 * 14 * 256**4 < F(1, 2**190)
    a = [sum(sites(i)) for i in range(11)] * 4
    rank = sum(min(n, 121) for n in a)
    assert sum(a) == 4608 and rank == 4552
    assert (
        16 * 256 * sum(comb(sum(a), i) for i in range(601)) * 2 ** (190 + 30 * 44)
        < 2**rank
    )


if __name__ == "__main__":
    contraction()
    grade_check()
    high()
