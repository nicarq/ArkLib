from fractions import Fraction as Q

import dshift
from complete import orders
from nearjoint import bands, p
from suffix import window
from together import columns, lows, union
from upper29 import A, clipped, histogram, up

assert __debug__


def prior():
    orders()
    assert 86 * 8 == len(range(132, 218)) * 8
    loss = {151, 152} | set(range(184, 195))
    for j, t in enumerate([65, 109, *range(66, 109)]):
        C = window(t) - loss
        assert {218, 219, 2 * t, 2 * t + 1}.isdisjoint(C)
        assert len(C) - 65 - j >= 26
    assert 2 * (26 * 1024 - 4091) - 32768 > 10000
    for r in range(24, 257):
        assert 4 * (8 * (86 - 65) * r - 3580) - 64 * r >= 272
    for r in range(22, 257):
        assert 4 * (8 * (136 - 110) * r - 4091) - 64 * r >= 532
    assert 4 * (8 * (136 - 110) * 128 - 4091 - 511) - 8192 > 70000


def groups(t, c):
    return {(8 * (256 * t - 16768 + c) + j) // 11 for j in range(8)}


def extras(E, C, avoid=None):
    rows = [i for i in range(65 if avoid is None else 66, 109) if i != avoid]
    J = sorted(E - C)[: len(rows)]
    for t in rows[: len(J)]:
        assert all(16768 <= 256 * t + j < 28032 for j in J)
    return len(J)


def keys(k):
    B = range(2 * k, 2 * k + 2)
    X = {64 * b + j for b in B for j in range(4, 12)}
    Y = {64 * b + j for b in B for j in range(14, 22)}
    Z = {64 * b + 25 for b in B}
    W = set(range(216, 224))
    assert X.isdisjoint(W) and Y.isdisjoint(W)
    assert len(X | Y | Z) == 34
    assert Z & W == ({217} if k else set())
    return X | Y | Z | W


def scalar(k):
    d = (
        2558
        + 3 * 511
        + 511
        + 4 * 255
        + 128 * (2 + sum(len(bands(k, b)) for b in range(4)))
    )
    assert d == 7158 + 256 * k
    return d


def anchor(k, t):
    S = dshift.affected()
    B = range(2 * k, 2 * k + 2)
    bad = {
        64 * b + j
        for b in range(4)
        for j in range(64)
        for i in bands(k, b)
        if i < 12 and (64 * i + j) // 3 in S
    }
    ob = union(columns(i) for i in lows(k) if i < 12)
    E = (
        set(range(4, 254))
        - keys(k)
        - S
        - bad
        - set(range(129, 141))
        - {218, 219, 2 * t, 2 * t + 1}
        - {64 * b + j for b in B for j in (12, 13)}
    )
    if k:
        E -= {154, 155}
    assert all(
        32 * (i - 12) + j // 2 not in {t, 109}
        for b in range(4)
        for i in bands(k, b) & {14, 15}
        for j in range(64)
        if 64 * b + j in E and (i == 14 or j < 28)
    )
    assert all(
        (64 * i + j) // 3 not in S | set(range(129, 141))
        for b in range(4)
        for i in bands(k, b)
        if i < 12
        for j in range(64)
        if 64 * b + j in E
    )
    touch = union(groups(t, c) for c in ob)
    C = {i for i in E if (t != 109 or i < 128) and not groups(t, i) & touch}
    for g in union(groups(t, c) for c in C):
        assert (256 * t - 16768) * 8 <= g * 11 and (g + 1) * 11 <= min(
            8 * 11264, (256 * t + 256 - 16768) * 8
        )
    m = len(C) - 109 + extras(E, C, t)
    d = scalar(k)
    if t == 109:
        bits = (16 * (m * 1024 - d) - 2 * 256 * m) // 3 - 32768 - 32 * 44
        assert bits > 1600
    else:
        top = max(
            sum((8 * (256 * t - 16768 + c) + j) % 11 == 10 for c in C) for j in range(8)
        )
        bits = min(
            (8 * (m * r - d) - 2 * top * r) // 3 - 64 * r - 32 * 44
            for r in range(200, 2049)
        )
        assert bits >= 437
    print("anchor", k, t, len(E), len(C), m, bits)


def late(k):
    E = set(range(2, 256)) - keys(k)
    C = set(range(2, 148)) & E
    other = [b for b in range(4) if 28 in bands(k, b)]
    assert other == ([0, 1] if k else [2, 3])
    if not k:
        extra = [*range(20, 40), 60, 61]
        C.update(148 + j for j in extra)
        E -= {64 * b + j for b in other for j in extra}
    assert C <= E
    assert all(2 <= x < 216 for x in C)
    for c in C:
        t = 82 + c // 8
        assert 82 <= t <= 108
        cell = 15808 + t * 128 + 16 * (c % 8)
        assert cell == 28 * 1024 + 16 * (c - 148)
        assert cell + 16 <= 29 * 1024
        if cell >= 28 * 1024:
            assert all(64 * b + c - 148 not in E for b in other)
    m = len(C) - 110 + extras(E, C)
    assert m == 66
    bits = min(
        4 * (8 * m * r - scalar(k) - 2047) - 64 * r - 21 * 32 for r in range(19, 257)
    )
    print("late", k, len(E), len(C), m, bits)
    assert bits >= 396


def price():
    assert 29920 - 29696 == 14 * 16
    assert (15808 + 109 * 128) - 29696 == 4 * 16
    assert 30048 + 3 * 16 - 29696 == 25 * 16
    assert 110 * 3 // 4 == 82 and 8 * (109 - 82) == 216
    n = 2048 + 2047 + 255
    t = Q(22, 240)
    a = up(clipped(histogram(), t))
    b = up(A + t * t)
    count = 4 * 2 ** (32 * (18 + 2 * 18))
    assert count * a**n * 2 ** (8192 + 390) < t**398
    assert count * b ** (n // 2) * 2 ** (4096 + 390) < t**398
    assert 3 * p(390) < p(388)
    total = 2 * (p(1290) + p(210) + 2 * p(178) + 2**40 * p(272) + p(194))
    assert total < p(175)
    assert p(174) + Q(101, 100) * total < p(173)
    print("all seven below 2^-173")


if __name__ == "__main__":
    prior()
    for k in range(2):
        for t in (92, 109):
            anchor(k, t)
        late(k)
    price()
