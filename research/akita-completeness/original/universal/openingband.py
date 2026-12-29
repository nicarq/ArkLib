from fractions import Fraction as F
from functools import cache
from math import comb, factorial, isqrt

assert __debug__
q = 2**32 - 99
Q = q**4
C = F(7, 54)
c = [C * (1 - F(1, 8 ** (8 - j)) / (1 - C) ** (7 - j)) for j in range(8)] + [F(0)] * 3
scale = 2**512


def up(x, y):
    return (x + y - 1) // y


def root(x, y):
    return 1 + isqrt(x * y)


@cache
def leaf(d, p):
    if d >= 8:
        return scale
    a = c[d]
    h = sum(
        comb(p, j) * (1 - a) ** (p - j) * a**j * F(comb(2 * j, j), 4**j)
        for j in range(p + 1)
    )
    return up(h.numerator * scale, h.denominator)


@cache
def moment(seq, k=1, p=1):
    if len(seq) == 1:
        return up(leaf(seq[0], p) ** k, scale ** (k - 1))
    l, r = seq[: len(seq) // 2], seq[len(seq) // 2 :]
    a = root(moment(l, 2 * k, p), moment(r, 2 * k, p))
    if k > 1:
        b = root(moment(l, k - 1, p * 2), moment(r, k - 1, p * 2))
        a += up(comb(k, 2) * b, 2**127)
    return min(a, scale)


def main():
    assert Q * 2**127 < (Q - 1) ** 2
    assert (1 - C / 2) ** 500 * 2**49 >= 1
    a, b = 0, 0
    for j in range(11):
        seq = tuple((8 * (x // 16) + j) % 11 for x in range(4096))
        a = max(a, moment(seq))
        for i in range(12):
            for z in (0, 1):
                b = max(
                    b, moment(tuple(d for x, d in enumerate(seq) if x >> i & 1 == z))
                )
    print("moments", a / scale, b / scale, flush=True)
    assert (a * 2**265) ** 2 * 2 < scale**2
    assert (b * 2**139) ** 10 * 2**5 < scale**10
    density = F(Q - 1, Q - 2) ** 12
    cost = 4 * comb(12, 2) * F(1, Q**2) + 10 * density * (Q - 1) * F(
        a * Q + 24 * b, scale * Q
    ) / (2**15 - 1)
    print("point cost in 2^-146", float(cost * 2**146))
    assert cost * 2**146 < F(9, 10)
    assert (1 - C) ** 8 > F(1, 4)
    assert 20 * 2 * F(1, 2**156) + cost < F(1, 2**145)
    eta = F(2**32, q)
    opened = 120 * (F(65**2, q**8) + F(2 * 256 * factorial(8), 2**178) * eta**32)
    score_point = (
        4 * comb(12, 2) * F(1, Q**2)
        + 10 * density * (Q - 1) * F(a * Q + 24 * b, scale * Q) / 52999
    )
    assert F(53000, 2**15) ** 10 < 2**7
    opening = opened * 2**136 + F(1, 1024) + F(1, 512) + score_point * 2**136
    aux = F(77, 2**150) + F(2 * 8 * 12 * 256 + 48 + 20 * 256, 2**166) * eta**64
    aux = (aux + F(512, 2**160) + F(40, 2**156)) * 2**136
    print("scaled E,O", float(aux), float(opening))
    assert aux < F(5, 1000) and opening < F(4, 1000)
    for t in range(66, 96):
        start = 8 * (256 * t - 16768)
        outside = ((start + 10) // 11 * 11 - start) + (start + 2048) % 11
        assert outside <= 20
    assert 2 * 1470000 * 500 < q
    loss = F(49, 500) * 7
    for rows in range(1, 31):
        n = 4096 * rows
        lim = (
            2 * n - 2048 * rows - 112 * rows * 15 - 1180 - loss * (n + 512 * rows)
        ) / (2 * loss)
        scorelim = (
            2 * n
            - 2048 * rows
            - 112 * rows * F(157, 10)
            - 1180
            - loss * (n + 512 * rows)
        ) / (2 * loss)
        print(rows, int(lim), int(scorelim))
        assert lim > 0


if __name__ == "__main__":
    main()
