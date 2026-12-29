import sys
from fractions import Fraction as Q
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))
from bipartite import cells
from tiles import TABLE, UNIT
from valuation import bound

assert __debug__
cases = [
    ("two products", 4110, 4470, 901, 901, 6000, 394, 0),
    ("2+2", 2693, 2797, 901, 901, 9500, 590, 0),
    ("4+4", 1771, 1864, 613, 811, 13000, 926, 951),
    ("7+5", 1674, 1776, 573, 771, 13500, 1020, 1023),
    ("6+6", 1581, 1692, 536, 733, 14000, 1075, 1123),
    ("2x5", 1055, 1201, 373, 586, 17000, 1803, 1732),
    ("2x6", 975, 1145, 334, 535, 17500, 1881, 1881),
    ("4x3", 1207, 1329, 420, 624, 16000, 1474, 1522),
]


def base(E, A, B):
    D = [
        A * UNIT * max(0, i * 50 - 49 - 9632) ** 2 // (100 * 19040**2)
        for i in range(575)
    ]
    M = [
        B * UNIT * max(0, i * 50 - 49 - 12096) ** 2 // (1000 * 17472**2)
        for i in range(575)
    ]
    k = (E + 49) // 50
    return max(
        TABLE[min(k + i + j, len(TABLE) - 1)] - v - w
        for i, v in enumerate(D)
        for j, w in enumerate(M)
    )


def extra(u, m, d, n, y, i):
    w = [1] + [p[m] ** d for p in u]
    v = sum(p * cells(h, n, 2)[i] for h, p in zip((2, 4, 8, 16), w))
    assert v * 2**148 <= (n * (2 * y) ** 2) ** i


def main():
    assert 574 * 50 >= 2 * 14336
    assert 1000 * (28672 - 12096) ** 2 <= 901 * 17472**2
    q = 2**32 - 99
    assert 100 * 2 ** (32 * 2048 * 6) < 101 * q ** (2048 * 6)
    for tag, x, y, m, l, E, A, B in cases:
        r = Q(7 * x * x + y * y, 8 * 9520**2)
        s = Q(7 * m + l, 8000)
        b = base(E, A, B)
        z = Q(b, UNIT) + Q(A, 100) * r + Q(B, 1000) * s
        assert z <= Q(39, 40)
        print(tag, E, A, B, b, float(z), flush=True)
    p = Q(101, 100)
    ex = (
        p * (60 * Q(1, 2**158) + 60 * 44 * Q(1, 2**40958))
        + 18 * p * p * Q(1, 2**148)
        + Q(39, 40) ** 4096
    )
    assert ex < Q(1, 2**143)
    u = [bound(i) for i in range(3)]
    u[2][2] = Q(1, 1 << 129)
    for m, d, x, y, i, j in [
        (2, 5, 1055, 1201, 78, 82),
        (2, 6, 975, 1145, 95, 96),
        (4, 3, 1207, 1329, 63, 66),
    ]:
        extra(u, m, d, 128, x, i)
        extra(u, m, d, 64, y, j)


if __name__ == "__main__":
    main()
