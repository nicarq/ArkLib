from collections import Counter
from fractions import Fraction
from math import comb, gcd, isqrt, prod

assert __debug__

Q = 2**32 - 99
D = 2048
PERIOD = 11
START = 2560 * 6 + 1024 * 11 // 8
END = START + 1024 * 11
INTERIOR = range(66, 109)
ONE = 256
PREFIX = 2048 * 32 // D
OUTER = 11264 * 256 // D


def order(m):
    x = Q % m
    n = 1
    while x != 1:
        x = x * Q % m
        n += 1
        assert n <= m
    return n


def field_and_pivots():
    assert all(Q % i for i in range(2, isqrt(Q) + 1))
    assert Q % 8 == 5 and 2 * 64**2 < Q
    assert order(4096) == 1024 and order(11) == 5
    assert gcd(order(4096), order(11)) == 1
    starts = [(11 * g) % 8 for g in range(8)]
    powers = [i + 256 * start for start in starts if start < 4 for i in range(256)]
    assert sorted(powers) == list(range(1024))
    assert prod([8] * 11) >= Q
    assert 3 * sum(8**j for j in range(11)) >= Q // 2
    h = Q // 2
    tops = (h + 4) // 8 - ((-h + 4) // 8) + 1
    error = 22 * Fraction(tops, Q) ** 1024
    assert error * 2**3067 < 1
    assert 11 * D - D - (D - 1) == 9 * D + 1
    print("circulant failure < 2^-3067, residual scalar rank", 9 * D + 1)


def slices():
    assert (START, END) == (65 * ONE + 128, 109 * ONE + 128)
    assert list(INTERIOR) == [
        r for r in range(110) if START <= ONE * r and ONE * (r + 1) <= END
    ]
    counts = Counter((ONE * r - START) % PERIOD for r in INTERIOR)
    assert len(counts) == PERIOD and sorted(counts.values()) == [3] + [4] * 10
    assert PREFIX == 32 and OUTER == 1408
    assert 8 * 256 * 32 <= PREFIX * D
    assert 256 * 32 <= PREFIX * D
    assert 128 * 32 <= PREFIX * D
    assert (1024 // 8) * (D // 256) * PERIOD == 11264
    assert 1024 * PERIOD == 11264
    assert (8 * ONE) % PERIOD != 0
    for j in range(48, 59):
        for i in [j, j + 30]:
            assert PREFIX <= i < ONE <= i + 220 < OUTER
            assert i % PERIOD == (i + 220) % PERIOD
            assert i % 5 == (i + 220) % 5
        assert (j + 30) % 30 == j % 30
    assert gcd(30, PERIOD) == 1
    assert {j % PERIOD for j in range(48, 59)} == set(range(PERIOD))
    print("repetitions by phase", sorted(counts.items()))


def touched(j):
    return [
        (u // 128, (u % 16) // 2, u // 16 % 8, u % 2)
        for i in range(60)
        if 0 <= (u := j + 512 * i - 15808) < 110 * 128
    ]


def windows():
    masks = Counter()
    for j in range(512):
        cells = touched(j)
        active = [k for k in cells if k[0] in INTERIOR]
        assert len({k[0] % PERIOD for k in active}) == len(active)
        assert len(active) in {10, 11}
        assert len({k[1:] for k in active}) == 1
        assert sum(60 <= k[0] < 65 for k in cells) <= 2
        masks[len(active)] += 1
    for start in range(0, 512, 128):
        tags = [
            (r % PERIOD, a, b, c)
            for j in range(start, start + 128)
            for r, a, b, c in touched(j)
            if r in INTERIOR
        ]
        assert len(set(tags)) == len(tags)
    print("distinct active rows per pair", sorted(masks.items()))


def group_columns():
    patterns = set()
    for base in range(0, 1024, 64):
        groups = set()
        for p in range(base, base + 64):
            rows = [
                k // 128
                for i in range(30)
                if 0 <= (k := p + 1024 * i - 15808) < 110 * 128
            ]
            targets = [k for k in rows if k >= 65]
            assert (
                len(targets) in (5, 6) and len([k for k in rows if 60 <= k < 65]) <= 1
            )
            assert targets == list(range(targets[0], 110, 8))
            assert len({(k * ONE - START) % PERIOD for k in targets}) == len(targets)
            assert not (65 in targets and 109 in targets)
            groups.add(tuple(rows))
        assert len(groups) == 1
        patterns.update(groups)
    assert len(patterns) == 8
    for j in range(40, 51):
        for i in (j, j + 128):
            assert i // 128 == (i + 30) // 128
            for k in (i, i + 30):
                assert PREFIX <= k < ONE <= k + 220 < OUTER
                assert k % PERIOD == (k + 220) % PERIOD and k % 5 == (k + 220) % 5
    assert gcd(8 * ONE, PERIOD) == 1
    assert len({j % PERIOD for j in range(40, 51)}) == PERIOD
    print("single-column patterns", len(patterns))


def minors():
    for a in range(PERIOD):
        digits = [(8 * a + i) % PERIOD for i in range(4)]
        assert len([p for p in digits if p < 10]) >= 3
    top_counts = []
    for low in (sum(-4 * 8**i for i in range(10)), sum(3 * 8**i for i in range(10))):
        top_counts.append(
            {v for v in range(-4, 4) if -(2**31) <= low + v * 8**10 < 2**31}
        )
    assert all(len(x) == 4 for x in top_counts) and len(set.union(*top_counts)) == 5
    price = (Fraction(2**32, Q) * Fraction(5, 4)) ** D
    assert price < 2**660
    assert 8 ** (3 * 256) == 2**2304
    assert 2 * 8 * 6 * price * 2**1637 < 8 ** (3 * 256)
    print("eight projection minors on both signs, failure < 2^-1637")


def root_parity():
    for base in (40, 168):
        for j in range(base, base + 30):
            assert PREFIX <= j < ONE <= j + 220 < OUTER
            assert (j + 220) % 11 == j % 11 and (j + 220) % 5 == j % 5
    assert (1 << 87) <= comb(64, 31) * comb(33, 10)
    assert ((1 << 87) // comb(64, 31)) * comb(63, 30) * 25 > 12 * (1 << 87)
    tail = sum(comb(1024, i) * 12**i * 13 ** (1024 - i) for i in range(128))
    assert (64 * tail << 300) < 25**1024
    cos = Fraction(94, 100)
    assert cos > Fraction(1, 2) and 4 * cos**3 - 3 * cos > Fraction(1, 2)
    assert (1 + 8 * cos**128) ** 64 * 2**202 < 9**64
    assert 2 * (30 * 4) ** 2 < Q
    for i in range(D):
        digit = (1 + (i == 1), 1, 1, 1, 2) if i % 32 else (0,) * 5
        assert sum(digit) % 3 == (i == 1)
        assert 0 <= sum(a * 128**k for k, a in enumerate(digit)) <= Q // 2
    print("paired-pattern parity exception < 2^-201 on the unit class")


if __name__ == "__main__":
    field_and_pivots()
    slices()
    windows()
    group_columns()
    minors()
    root_parity()
