from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations

assert __debug__

q = 2**32 - 99


def tile(r, b):
    return (30 + 10 * r + b) % 64


def positions(r, donors, columns):
    lo = 4 + 8 * (r - 16)
    return {
        (256 * (lo + t) + j - 16768) // 11
        for t in donors
        for j in columns
        if 256 * (lo + t) + j >= 16768
    }


@lru_cache(None)
def available(r, b):
    partners = [
        (s, j)
        for s in [12, 13, *range(16, 23)]
        for j in range(10)
        if tile(r, b) == tile(s, j)
    ]
    raw = [(s, j) for s, j in partners if s >= 16]
    openings = [(s, j) for s, j in partners if s < 16]
    assert len(openings) <= 1 and (r != 23 or not openings)
    assert len(raw) <= 2
    assert len({j for s, j in partners} | {b}) == len(partners) + 1
    if b < 4:
        assert len(raw) == 1 and raw[0][1] >= 4
    used = {b, *(j for s, j in raw)}
    free = tuple(j for j in range(256) if j // 64 not in used)
    assert len(free) >= 192
    return free, 9 * len(raw)


@lru_cache(None)
def first(r, g, donors):
    lo = 4 + 8 * (r - 16)
    start = 128 if r == 23 else 0
    n = g + len(donors)
    assert start + 10 + n <= 256
    for j in range(start, start + 11):
        hits = 0
        for t in donors:
            a = 256 * (lo + t) + j - 16768
            assert a >= 0
            hits += (a + n - 1) // 11 - a // 11 + 1
        if hits <= g:
            return j
    return None


@lru_cache(None)
def second(r, b, n):
    free, _ = available(r, b)
    if n > len(free):
        return 1000
    return len(positions(r, range(9), free[:n]))


def witness(r, b, g):
    _, e = available(r, b)
    choices = range(5 if r == 23 else 0, 9)
    for k in reversed(range(1, len(choices) + 1)):
        for donors in combinations(choices, k):
            j = first(r, g, donors)
            if j is None:
                continue
            width = 8 * k - 4 * (0 in donors) - 4 * (8 in donors)
            n = g + e + 19 - width
            if n < 9 or (b >= 4 and g + 2 <= width):
                return donors, j, None
            if second(r, b, n) <= g:
                return donors, j, n
    raise AssertionError((r, b, g))


def projected(n):
    return max(4096 + 8192 * n, 2048 + 2 * 8192 + (2 * n - 4) * 5824)


def verify():
    assert len({tile(r, b) for r in range(23, 29) for b in range(10)}) == 60
    for r in range(23, 29):
        all_rows = positions(r, range(9), range(256))
        assert len(all_rows) <= (82 if r == 23 else 211)
        for b in range(10):
            available(r, b)
            for g in range(5, len(all_rows) + 1):
                witness(r, b, g)
    assert q**1024 > 2**32767
    assert 2 * 32767 - projected(4) > 10000
    for p in range(1, 10):
        assert (p + 1) * 32767 - projected(5 + p) >= 510
    for s in (1, 2):
        assert 4 * (1024 * s - 128) - 2048 * s >= 1536
    assert F(2**32, q) ** (9 * 2048) < 2
    assert 18 * F(5 * 8**9, q) ** 256 < F(1, 2**679)
    c = F(sum((16 - abs(i)) ** 2 for i in range(-15, 16)), 16**4)
    assert (q * F(2**32, q) ** 4 * c**8) ** 1000 < F(1, 2**4657)
    assert F(4657 * 7 * 2048, 4000) - 4096 > 12000
    assert q**960 > 2**30000
    assert 64 * (
        6 * F(1, 2**510)
        + 2 * F(1, 2**679)
        + 6 * F(1, 2**1536)
        + F(1, 2**3000)
        + F(1, 2**12000)
        + F(1, 2**18000)
    ) < F(1, 2**501)
    print("150 products in 64 tiles, every positive local general-position rank")


if __name__ == "__main__":
    verify()
