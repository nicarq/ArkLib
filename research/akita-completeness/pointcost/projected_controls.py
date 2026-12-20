from collections import Counter
from fractions import Fraction as F
from itertools import product

from all_openings import Q
from empty_slot import mul, packed
from projected_slots import pairs, probability


def rank_binary(rows):
    steps = {}
    for x in rows:
        while x:
            v = x.bit_length()
            if v not in steps:
                steps[v] = x
                break
            x ^= steps[v]
    return len(steps)


def order_check():
    mask = (1 << 128) - 1
    x = 1
    for i in range(128):
        shifts = [(x << (8 * j) & mask) ^ (x >> (128 - 8 * j)) for j in range(16)]
        k = rank_binary(shifts)
        assert k == (128 - i + 7) // 8
        x ^= x << 1
    for b in (2, 3):
        for n, w in ((4, 2), (8, 4)):
            m = 1 << b
            for mask in range(1, 1 << n):
                for u in range(1, 1 << w):
                    stride = n // w

                    def shifted(a, r, n=n):
                        return (a >> (r % n) & 1) * (1 - 2 * ((r // n) % 2))

                    f = [
                        [
                            sum(
                                (u >> k & 1) * shifted(mask, w * j + k - i)
                                for k in range(w)
                            )
                            for i in range(n)
                        ]
                        for j in range(stride)
                    ]
                    k = rank_binary(
                        [sum((a & 1) << i for i, a in enumerate(row)) for row in f]
                    )
                    total = 0
                    for co in product(range(m), repeat=stride):
                        if all(
                            sum(x * y for x, y in zip(col, co)) % m == 0
                            for col in zip(*f)
                        ):
                            assert all(x % (m // 2) == 0 for x in co)
                            total += 1
                    assert total == 2 ** (stride - k)
    print("all shift valuations and lifted row kernels for toy lengths 4,8")


def arithmetic():
    for i in range(128):
        v = [int(j == i) for j in range(128)]
        actual = packed(v)
        k = i % 64 // 4
        y = 4 * (i // 64)
        d = i % 4
        expected = [0] * 128
        for t in (0,) if d == 0 else (-d, d):
            a = k + 16 * (y + t)
            expected[a % 128] += 1 - 2 * int(a < 0 or a >= 128)
        assert actual == expected
    basis = [[int(i == k * 16) for i in range(128)] for k in range(8)]
    one = basis[0]
    e = [mul(one, [int(j == k) for j in range(4)]) for k in range(4)]
    for i in range(4):
        for j in range(4):
            x = mul(e[i], [int(r == j) for r in range(4)])
            assert x[0] == (1 if i == j == 0 else 2 if i == j else 0)
    t = [one]
    for _ in range(4):
        t.append(mul(t[-1], (0, 1, 0, 0)))
    assert all(t[4][i] - 4 * t[2][i] + 2 * one[i] == 0 for i in range(128))
    assert all(2 * t[2][i] - one[i] == (2 * e[2][i] + 3 * one[i]) for i in range(128))
    inverse = [7 * a - 2 * b for a, b in zip(one, t[2])]
    unit = [2 * b - a for a, b in zip(one, t[2])]
    assert mul(unit, (3, 0, -2, 0)) == one and inverse == [
        3 * a - 2 * b for a, b in zip(one, e[2])
    ]
    print("packing equals the integral K basis, trace pairing and local unit")


def layout():
    for j in range(256):
        assert len({(48 * j + i) // 1024 for i in range(16)}) == 1
    for r in range(11):
        top = sum((8 * r + i) % 11 == 10 for i in range(8))
        assert top == int(8 * r % 11 > 2)
    for length in (2, 3, 4):
        hist = Counter()
        for x in range(2 ** (3 * length - 1)):
            item = []
            for _ in range(length):
                digit = (x + 4) % 8 - 4
                item.append(digit % 4)
                x = (x - digit) // 8
            hist[tuple(item)] += 1
        assert len(hist) == 4**length and len(set(hist.values())) == 1
    print("low cells aligned, top criteria, modulo four grids")


def upper():
    for b, h in ((2, 1), (3, 1), (2, 2)):
        mass = F()
        total = F()
        for v in range(127, 0, -1):
            count = pairs(v) - pairs(v + 1)
            assert count >= 0
            p = min(1 - mass, F(count, 2**196))
            mass += p
            total += p * F(
                2 ** (4 * b), 2 ** (h * (4 * ((128 - v) // 8) + (b - 1) * 64))
            )
        assert mass == 1
        bound = probability(b, h) - F(1, 2**98)
        assert bound**2 >= F(2**32, Q) ** 2048 * total
    print("independent summation over all 127 support orders")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    order_check()
    arithmetic()
    layout()
    upper()
