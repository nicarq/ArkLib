from collections import Counter
from fractions import Fraction as F
from math import prod

from bridge import choices
from hashlaw import comparison, tau
from outerbands import fresh

assert __debug__
s = F(90, 10**6)
word = 16000 + 4 + 8 * 25
bits = 3780
assert 1 + 1 + 31 * F(".694") < 25
assert s * 8 * 224 * word < F(".693") * bits


def proof(fifth):
    rows = {
        j: (11 if fifth and 32 <= j < 80 else choices[4][j // 16])
        for j in range(512)
        if j // 16 != 13
    }
    assert len(rows) == 496
    for j, r in rows.items():
        i = r * 512 + j - 3312
        assert i % 512 == (j - 240) % 512
        assert i % 8 == j % 8 and i // 80 in fresh and i % 80 >= 32
    starts = set(rows)
    seen = set(range(208, 224))
    while starts:
        t = {j for j in starts if (j + 240) % 512 in seen}
        assert t
        seen |= t
        starts -= t
    counts = Counter(rows.values())
    print("rows", counts)
    one = max(2**11 * tau**64, 2**21 * tau**62)
    assert one < F(1, 2**92)
    g = 256 * 2
    e = g * 2 ** (4096 + (bits + 129) * len(counts)) * one**496
    e += g * (-1 + prod(1 + 2 ** (bits + 129) * one**n for n in counts.values()))
    assert e < F(1, 2**500)
    assert 1 + F(1, 2**128) < F(2**32, 2**32 - 99)
    print("joint hash error < 2^-128 except on 2^-372")


if __name__ == "__main__":
    comparison()
    proof(False)
    proof(True)
