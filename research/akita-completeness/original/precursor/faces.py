"""Donor layouts and the common endpoint exception for the L5 range proof."""

import sys
from collections import Counter
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "terminal"))
from profile import tight

from four import bound
from law import Q

from terminal import F, cache, density

assert __debug__
MAIN = ((84, 140, 140), (157, 213, 213), (181, 237, 238))
BROAD = ((133, 238, 244), (129, 241, 241), (132, 244, 244))
EARLY = ((98, 126, 244), (101, 122, 241), (97, 125, 244))
BITS = 20


def pattern(face, r):
    a, b, cut = face[r - 4]

    def index(k, j):
        return 256 * k + j

    assert 1108 <= index(r, a) < index(r, b) <= 1780 and a < b <= cut < 256
    assert all((index(r, i) - 1108) % 7 == 0 for i in [a, b])
    reserve = set(range(index(r, a), index(r, b)))
    frozen = set(range(index(r, a), index(r, cut)))
    if face == MAIN:
        for k in [4, 5, 6]:
            n = (1108 + 6 - index(k, cut)) % 7
            if n < 6:
                frozen.update(range(index(k, cut), index(k, cut) + n))
    else:
        for k in [4, 5, 6]:
            if r == k:
                continue
            if k == 4:
                frozen.update(range(index(4, 241), index(4, 244)))
            if k == 5:
                frozen.update(range(index(5, 245), index(5, 247)))
            if k == 6 and r == 5:
                frozen.update(range(index(6, 241), index(6, 243)))
    extra = set()
    donors = []
    for j in range(256):
        count = 0
        for k in [4, 5, 6]:
            i = index(k, j)
            if not 1108 <= i < 1780 or i in frozen:
                continue
            t = (i - 1108) % 7
            if t == 6:
                continue
            assert not (k == r and a <= j < cut)
            count += 1
            top = i + 6 - t
            if (top - cut) % 256 < (j - cut) % 256:
                extra.add(top)
        assert count >= 1
        donors.append(count)
    ratio = F(1)
    for i in extra:
        n = 0
        while i - 1 - n in frozen and n < 6:
            n += 1
        assert 1 <= n < 6 and i not in reserve
        ratio *= (1 + F(1, 4 * 32**n)) ** 128
    assert ratio <= F(11, 10)
    return donors, ratio


def check():
    for r, (a, b, _) in enumerate(MAIN, 4):
        order = [2, 1, 0, 7, 6, 5, 4, 3] if r == 5 else [1, 2, 3, 4, 5, 6, 7, 0]
        locations = tuple(
            sum((j >> k & 1) << i for k, i in enumerate(order)) for j in range(256)
        )
        v = tuple(int(a <= j < b and (j - a) % 7 < 5) for j in locations)
        assert sum(v) == 40 and len(set(locations)) == 256
        assert (Q - 1) * F(Q - 1, Q - 2) ** 8 * tight(v, 1, 16) < F(1, 2**170)
    assert bound(7) < F(1, 2**170)
    for r in range(4, 8):
        for i in range(8):
            for z in (0, 1):
                assert bound(r, i, z) < F(1, 2**38)
    err = F(4 * comb(8, 2), Q**2) + 4 * 2**BITS * (F(1, 2**170) + F(16, 2**38 * Q))
    assert err < F(1, 2**139)
    for face in (MAIN, BROAD, EARLY):
        costs = [pattern(face, k)[1] for k in (4, 5, 6)]
        inactive = (1 + F(7, 4096) * density**12) ** 32
        assert max(costs) * density ** (128 * (56 + 102 + 4)) * 40 * inactive < 45
        rows = layout(face)
        print(face, sum(rows.values()), len(rows), list(map(float, costs)))


@cache
def layout(face):
    rows = [pattern(face, r)[0] for r in (4, 5, 6)]
    out = Counter()
    for j in range(64):
        charges = [row[j + k * 64] for row in rows for k in range(4)]
        counts = tuple(charges.count(m) for m in (1, 2, 3))
        assert sum(counts) == 12
        out[(int(j >= 12) + int(j >= 21) + int(j >= 24), counts)] += 1
    return out


if __name__ == "__main__":
    check()
