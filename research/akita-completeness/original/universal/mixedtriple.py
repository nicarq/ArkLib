from fractions import Fraction as Q
from itertools import product

assert __debug__

C = 256
ETA = Q(2**32, 2**32 - 99)


def chunks(row, column):
    start = 8 * (2 + 2 * row + column)
    return range(start, start + 8)


def copy_bound():
    for row in range(2):
        H = range(row, row + 6)
        touched = {x // 11 for j in H for x in chunks(row, j)}
        for j in H[:-1]:
            counts = [
                sum(x // 11 == g and x % 11 < 10 for x in chunks(row, j))
                for g in touched
                if (g + 4) % 8 not in touched
            ]
            assert max(counts) >= 2
    omitted = list(chunks(0, 5))
    assert len({x // 11 for x in omitted}) == 1 and all(x % 11 < 10 for x in omitted)
    single = (Q(5, 4) * ETA * 2**3 / 8**2) ** C
    assert 10 * single + (ETA / 8**8) ** C < Q(1, 2**680)


def test(H, t, i, y):
    assert t in H
    p = 0
    v = [0] * 8
    for r, j in product(range(2), H):
        for x in chunks(r, j):
            if (i, t) == (r, j):
                if x // 11 == y:
                    p += 3 - int(x % 11 == 10)
            else:
                k = ((1 - 2 * i) * (x // 11 - y)) % 4
                v[k + 4 * int(r != i)] += 3
    assert p > 0
    return p, v


def factor(H, t, y, z):
    p, v = test(H, t, 0, y)
    h, w = test(H, t, 1, z)
    lost = h * v[0] + p * w[0]
    lost += sum(min(h * x, p * b) for x, b in zip(v[1:], w[1:]))
    return Q(p * h - lost, p + h)


def mixed():
    copy_bound()
    assert factor((0, 1, 5), 1, 2, 4) == 2
    assert factor((0, 5), 0, 2, 3) == Q(4, 3)
    assert factor((5,), 5, 5, 7) == Q(45, 11)
    assert ETA**C < 2
    assert Q(1, 2**340) + ETA**C * Q(1, 2 ** (4 * C // 3)) < Q(1, 2**339)


if __name__ == "__main__":
    mixed()
    print("mixed rank relation below 2^-339")
