from fractions import Fraction as F
from math import prod

if not __debug__:
    raise RuntimeError("Use Python assertions.")

Q = 2**32 - 99
WORDS = 2048 * 512
MASKS = 4097**64 - 1
SIGNS = 2**256
LOW = 127
TOP = 15


def layout():
    assert 2 * (2**32 - Q) * WORDS < 2**32
    assert sum(63 * 128**j for j in range(4)) + 7 * 128**4 < Q // 2
    assert 2 * 2048**2 < Q
    assert 1024 * 51 * 64 < Q // 2
    assert 128**4 * 16 == 2**32
    assert 2 * 99 * WORDS < 16 * 127**4
    assert 8 * 128**4 - Q // 2 == 50
    assert Q // 2 < 9 * 128**4 - 63 * (128**4 - 1) // 127
    print(
        "common row size",
        WORDS,
        "full signs",
        SIGNS.bit_length() - 1,
        "mask count bits",
        MASKS.bit_length(),
    )


def plane_size(c):
    return TOP if c % 5 == 4 else LOW


def bits(p):
    assert 0 < p < 1
    n = p.denominator.bit_length() - p.numerator.bit_length()
    return n - int(p * 2**n >= 1)


def early():
    total = F(0)
    margins = []
    for r in range(60):
        row = [
            c
            for c in range(2560)
            if 256 * r <= 30 * (c // 5) and 6 * c + 6 <= 256 * (r + 1)
        ]
        assert all(30 * (c // 5) >= 256 * r for c in row)
        p = sum(c % 5 != 4 for c in row)
        t = len(row) - p
        choices = prod(plane_size(c) for c in row)
        numer = 8 ** (r + 17)
        assert choices == LOW**p * TOP**t and numer < choices
        denominator = choices**2048
        margin = denominator.bit_length() - 1 - 2048 * (r + 17) * 3
        assert (numer**2048) << margin < denominator
        margins.append((margin, r, p, t))
        total += F(1, 2**margin)
    fee = 2 * 2 * SIGNS * MASKS * Q**256 * total
    print(
        "least margin in bits, row, lower, top",
        min(margins),
        "after all queries",
        bits(fee),
    )
    return fee


def differences():
    fee = F(0)
    for lo, hi in [(0, 32), (32, 60)]:
        bins = {}
        for r in range(lo, hi):
            for c in range(2560):
                j = 6 * c - 256 * r
                if 0 <= j and j + 6 <= 256 and c % 5 != 4:
                    bins.setdefault(j, []).append(c)
        varying = sum(len(cols) - 1 for cols in bins.values())
        allcols = [c for cols in bins.values() for c in cols]
        assert len(allcols) == len(set(allcols))
        rank = varying * 16
        assert rank > 10000
        x = 2 * MASKS * F(Q**128, LOW**rank)
        print(
            "opening rows",
            lo,
            hi - 1,
            "columns minus references",
            varying,
            "after all masks",
            bits(x),
        )
        fee += F(1, 2 ** bits(x))
    return fee


def count():
    layout()
    tail = F(1, 2 ** (31 * 2048))
    assert LOW**4 * TOP > 2**31
    print("vanishing last polynomial exponent", bits(tail))
    rank = early()
    early_points = differences()
    print("after X averaging", bits(2**100 * rank))
    final = bits(tail + 2**100 * rank + early_points)
    assert final == 45757
    print("combined table fraction exponent", final)


if __name__ == "__main__":
    count()
