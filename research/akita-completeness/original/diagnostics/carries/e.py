from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb

assert __debug__
_ROOT = Q(1, 2**128) / (1 - Q(32792826, 10**10))
_L2 = 1 - Q(47198061, 10**10)
_DENSITY = Q(2**32, 2**32 - 99)**128
_EXCEPTION = 16*_ROOT + Q(1, 2**320)


def _profiles():
    columns = Counter(frozenset((6*j+i)//256 % 8 for i in range(6)) for j in range(2560))
    assert len(columns) == 16 and all(len(a) <= 2 for a in columns)
    blocks = []
    for b in range(1024):
        rows = Counter((16768 + 11*b + i)//256 for i in range(11))
        blocks.append({t: n for t, n in rows.items() if t < 109})
    assert blocks[152] == {72: 11}
    assert 16768 + 11*152 == 72*256 + 8
    assert all((j-448) % 1024 // 128 == 4 for j in range(16))
    assert sum(not r for r in blocks) == 11
    assert sum(n == 1 for r in blocks for n in r.values()) == 8
    assert comb(64, 31)*comb(33, 10) >= 2**87
    assert _EXCEPTION < Q(1, 2**123)
    assert _ROOT < Q(1, 2**127)
    assert all((15808+128*t) % 1024 == (448+128*(t % 8)) % 1024 for t in range(110))
    bounds = []
    for k in range(9):
        choices = list(map(set, combinations(range(8), k)))
        c = max(sum(n for s, n in columns.items() if s & a) for a in choices)
        full, cell = (max(sum(all(t % 8 in a or n < m for t, n in r.items())
                              for r in blocks) for a in choices) for m in (2, 1))
        bounds.append((c, full, cell))
    assert bounds == [(0, 11, 11), (347, 147, 146), (693, 287, 286),
                      (1034, 426, 426), (1370, 555, 554), (1673, 672, 671),
                      (1972, 788, 787), (2266, 904, 904), (2560, 1024, 1024)]
    print("columns, blocks with full products, blocks with cells", bounds)


def _chi_squared(m):
    total = 0
    for k in range(m):
        patterns = 2**(m-1-k)
        total += patterns * 2**(k+48)
        total += patterns * 2**k * sum(2**(m*j) for j in (1, 2, 3))
    return _DENSITY * total / 2**98


def _cells():
    assert comb(128, 31) >= 2**98
    assert all(comb(128, i) % 2 == 0 for i in range(1, 128))
    assert _chi_squared(1) < 4*Q(1, 2**25)**2
    assert _chi_squared(16) < Q(31, 10**6)**2
    assert (Q(43, 2) + Q(64, 2**25)) / _L2 + 64*_EXCEPTION < Q(21602, 1000)
    law = Counter({0: 1})
    for i in range(16):
        step = Counter()
        for k, n in law.items():
            for d in range(-8, 8):
                step[k + (1 if i % 4 == 0 else 2)*d*d] += n
        law = step
    assert law.total() == 2**64 and max(law) == 64*28
    assert sum(k*n for k, n in law.items()) == 28*43*2**63
    for threshold, cut, limit in (
        (32, 30, ".05754"), (38, 36, ".00255"), (45, 44, ".00001434"),
        (54, 53, "1.7e-9"), (60, 59, "4.8e-12"), (64, 63, "1.3e-14"),
    ):
        def moment(j):
            return Q(sum(max(0, k-28*cut)**j*n for k, n in law.items()), 2**64)
        gap = (Q(limit)-_EXCEPTION) * _L2 * 28*(threshold-cut) - moment(1)
        assert gap > 0 and gap**2 > _chi_squared(16)*moment(2)
        print("covered cell", threshold, limit)


if __name__ == "__main__":
    _profiles()
    _cells()
