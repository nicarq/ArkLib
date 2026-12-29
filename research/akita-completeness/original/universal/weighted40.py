import json
import sys
from fractions import Fraction as Q
from math import comb
from pathlib import Path

from setscharge import MAX_PLANE, UNIT, price_tile, table

assert __debug__


def join(a, b):
    return [
        sum(comb(j, k) * a[k] * b[j - k] for k in range(j + 1)) for j in range(len(a))
    ]


def repeat(a, n):
    if n == 1:
        return a
    if n % 2:
        return join(a, repeat(a, n - 1))
    z = repeat(a, n // 2)
    return join(z, z)


def moments(d, h, ko, kq, j):
    a = [sum((2 * x * x - 43) ** i for x in range(-8, 8)) for i in range(2 * d * j + 1)]
    assert all(x % 16 == 0 for x in a)
    a = [x // 16 for x in a]
    b = [x << i for i, x in enumerate(a)]
    c = repeat(join(join(a, b), join(b, b)), 128)
    assert c[1] == 0 and c[2] == 16 * 157352
    z = join(c, [(2 * (19264 - h)) ** i for i in range(len(c))])[::d]
    return join(
        repeat([x * ko**i for i, x in enumerate(z)], 240),
        repeat([x * kq**i for i, x in enumerate(z)], 272),
    )


def ratio(d, h, ko, kq, j, threshold):
    a = moments(d, h, ko, kq, j)
    p = [1]
    q = []
    norm = 0
    for r in range(j + 1):
        m = [sum(x * a[i + t] for t, x in enumerate(p)) for i in range(r + 1 + (r < j))]
        assert all(x == 0 for x in m[:r])
        sq = m[r]
        assert sq > 0 and p[r] == 1
        if r == j:
            coeff = [
                sum(p[i] * comb(i, t) * threshold ** (i - t) for i in range(t, j + 1))
                for t in range(j + 1)
            ]
            assert min(coeff) > 0
            return Q(coeff[0] ** 2, sq)
        alpha = Q(sum(x * m[i + 1] for i, x in enumerate(p)), sq)
        beta = Q(sq, norm) if norm else 0
        q, p = (
            p,
            [
                x - alpha * y - beta * z
                for x, y, z in zip([0] + p, p + [0], q + [0, 0], strict=True)
            ],
        )
        norm = sq
    raise AssertionError


def verify():
    for j in (10, 11):
        v = ratio(2, 19200, 60, 25, j, 4 * 512 * 485000000)
        print("quadratic", 4 * j, (v.numerator // v.denominator).bit_length() - 1)
        assert v >= 2 ** (137 if j == 10 else 150)
    w = ratio(4, 19000, 1, 1, 8, 16 * 512 * 4560**4)
    print("fourth", 64, (w.numerator // w.denominator).bit_length() - 1)
    assert w >= 2**149
    assert Q(758, 1000) + Q(5 * 4560**4, 10**16) <= Q(39, 40)
    assert Q(490 + 485, 1000) == Q(39, 40)
    assert Q(45, 100) + Q(1, 2) < Q(98, 100)
    assert Q(975, 1000) + Q(32, 2**13) < Q(98, 100)


def base(e, op, hs, d):
    total = 0
    for z in range(64):
        g = range((z - 30) % 64, 300, 64)
        b = [
            224 * (80 <= j < 272)
            + MAX_PLANE * (j < 240 and z not in op)
            + sum(e[3312 + 8 * i + j % 8] for i in g)
            for j in range(8 * z, 8 * z + 8)
        ]
        caps = [(x + 49 * i.bit_count()) // 50 for i, x in enumerate(hs[z])]
        c, h = (
            (Q(60 if z < 30 else 25, 10**9), 4800) if d == 2 else (Q(5, 10**16), 4750)
        )
        total += price_tile(b, op.get(z), caps, table(0, 0, 0, 4, d, c, h))
    return Q(total, 512 * UNIT)


def replay(path):
    out = []
    for line in path.open():
        _, e, op, _, hs = json.loads(line)
        op = {int(k): v for k, v in op.items()}
        y = [sum(e[i] for i in range(j, 3072, 512) if i % 3 != 2) for j in range(512)]
        second = Q(
            sum(
                (60 if j < 240 else 25) * max(0, x - 19200) ** 2
                for j, x in enumerate(y)
            ),
            512 * 10**9,
        )
        fourth = Q(sum(max(0, x - 19000) ** 4 for x in y), 512)
        out.append((base(e, op, hs, 2), second, base(e, op, hs, 4), fourth))
    a, b, c, d = map(max, zip(*out, strict=True))
    print(len(out), float(a), float(b), float(c), float(d) ** 0.25)
    assert a <= Q(490, 1000) and b <= Q(485, 1000)
    assert c <= Q(758, 1000) and d <= 4560**4


if __name__ == "__main__":
    verify()
    if len(sys.argv) > 1:
        replay(Path(sys.argv[1]))
