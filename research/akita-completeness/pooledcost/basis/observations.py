from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import ceil, comb
from pathlib import Path
from sys import path

path.insert(0, str(Path(__file__).resolve().parents[1]))
from slot_bound import DENSITY, Q, bias, collision, even_sum, word_check

TAU = F(201, 200)
SELECT = F(251, 250)
DELTA = 47
OMIT = DELTA // 2
EPS = F(1, 2**300)


def position(i):
    return divmod(16768 + 11 * i, 256)


def complete(r):
    return {c: i for i in range(1024) for a, c in [position(i)] if a == r and c <= 245}


def row(r):
    return [(256 * r + c - 16768) // 11 for c in range(256)]


def late_windows():
    assert 256 - 11 * OMIT == 3
    for u in range(11):
        for n in range(1, min(3, 11 - u) + 1):
            planes = range(8 * u, 8 * (u + n))
            assert len({s // 11 for s in planes}) <= 4
            assert sum(s % 11 != 10 for s in planes) >= 7 * n
    for r in range(66, 109):
        assert 0 <= min(row(r)) <= max(row(r)) < 1024
        assert len(complete(r)) >= 22
        for s in range(r):
            if s % 11 != r % 11:
                assert not set(complete(s)) & set(complete(r))
    ratio = F(2**32, Q)
    assert ratio ** (256 * 256) < 2
    one = 3 * 7 * 256 * 3 - 32 * 128 - 3 * 14 * 128
    assert one == 6656
    many = min(22 * k * 6144 - OMIT * 6144 - 32 * 128 * (14 + k) for k in range(2, 44))
    assert many == 63488
    assert F(2 ** (43 + 65 + 4 * (43 + 14) + 1), 2**one) < F(1, 2**6300)
    print("one row, multiple rows, common exception bits", one, many, 6300)


def windows(j, d, blocks):
    v = (171 * (j - d)) % 512
    return [(1024 * b + v + t - 15808) // 128 for b in blocks for t in (0, 512)]


def placements():
    tail = range(24, 29)
    for j in range(512):
        for d in range(3):
            choices = windows(j, d, tail)
            assert min(choices) >= 68 and max(choices) <= 108
            assert len({r % 11 for r in choices}) == 10
        assert any(
            len({r % 11 for d in (0, 1) for r in windows(j, d, pair)}) == 8
            for pair in combinations(tail, 2)
        )
        h = 171 * (j - 2) % 512
        for d in range(3):
            cols = [k // 48 for k in range(h, 12288, 512) if k // 16 % 3 == d]
            assert len(cols) == 8 and set(cols) == set(range(cols[0], 256, 32))
            labels = [
                (256 * r + c - 16768) // 11
                for r in range(65, 110)
                for c in cols
                if 0 <= 256 * r + c - 16768 < 11264
            ]
            assert len(set(labels)) == len(labels) == 352
    for c in range(256):
        u = [
            (256 * r + c - 16768) % 11
            for r in range(65, 110)
            if 0 <= 256 * r + c - 16768 < 11264
        ]
        assert Counter(u) == {d: 4 for d in range(11)}
        assert sum(8 * d % 11 <= 2 for d in u) == 12
    print("512 columns checked, eight distinct groups of 44 per plane")


def alignment():
    for b, starts in [(14, (66, 67, 68)), (15, (96, 97, 98))]:
        pairs = []
        for r in starts:
            assert (12288 + 32 * r) // 1024 == (12288 + 32 * (r + 11) + 31) // 1024 == b
            a, c = complete(r), complete(r + 11)
            pairs.extend((a[u], c[u]) for u in set(a) & set(c))
        assert len(pairs) > DELTA and len(set(sum(pairs, ()))) == 2 * len(pairs)
        print("aligned complete pairs", b, len(pairs))
    assert min(len(complete(r)) for r in range(66, 109)) == 22
    assert len(complete(65)) == len(complete(109)) == 11
    assert 22 + 11 > OMIT
    for b in range(12):
        cols = [
            c for c in range(256) if 1024 * b <= 48 * c and 48 * c + 15 < 1024 * (b + 1)
        ]
        labels = {
            i
            for i in range(1024)
            for u in range(11)
            if (16768 + 11 * i + u) % 256 in cols and 8 * u % 11 <= 2
        }
        assert len(labels) > OMIT
    assert TAU > SELECT * F(2**32, Q) ** (44 * 512 + 24 * 128)
    rank = 128 * F(5 * 8**10, Q) ** 128 / 5**49
    normal = comb(128, 4) * ((4 * 30**3 + 1) ** 4 - 1) // 2
    ordinary = F(172, 10**17) + SELECT * (
        2 * (rank + F(12 * normal, Q**4)) + 218 * F(1, 2**289)
    )
    assert ordinary < F(427, 10**12)
    extra = TAU * (
        45 * F(1, 2**63) + F(48, Q**4) + 12 * EPS + 27 * F(1, 16**128) + F(1, 2**6300)
    )
    assert extra < F(1, 2**48)
    print(
        "opening and extra losses in 10^-15",
        ceil(10**15 * ordinary),
        ceil(10**15 * extra),
    )


def low():
    word_check()
    count = 0
    total = F()
    for j in range(1, 17):
        n = comb(16, j) * (2**32 - 1) ** j
        count += n
        z = min(bias(1) ** 2, DENSITY * collision(121) * even_sum(j))
        total += n * z ** (44 - OMIT)
    assert count == 2**512 - 1 and total < EPS**2
    for cap, order in [(14336, 100), (103000, 48)]:
        assert SELECT * (1 + EPS * F(cap, 4816) ** order) < TAU
    print("21 slots, square sum times 2^600 below one, all moment orders checked")


if __name__ == "__main__":
    assert __debug__
    late_windows()
    placements()
    alignment()
    low()
