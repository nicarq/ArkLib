from fractions import Fraction as F
from math import comb

assert __debug__
q = 2**32 - 99
assert comb(128, 31) >= 2**98
for c in (0, 22, 43, 64):
    phases = [(256 * t + c - 16768) % 11 for t in range(66, 110)]
    assert all(phases.count(i) == 4 for i in range(11))
for z in range(11):
    assert any(all((8 * z + j + l) % 11 < 10 for l in range(3)) for j in range(6))
assert F(2**47, 2**98) ** 11 * 4096 < F(1, 2**548)
assert F(5 * 8**9, q) ** 256 * 4096 < F(1, 2**660)
assert 8 * 1024 <= 171 * 48 and 184 * 48 <= 9 * 1024
start = 128 * 2048 + 50688
for s in range(8):
    for j in range(256):
        assert (
            sum(
                171 * 2048 <= start + 2048 * h + 256 * s + j < 184 * 2048
                for h in range(32)
            )
            == 13
        )
assert 15**1024 < 2**4001 and q**1024 > 2**32767
for pivots, lo, hi in [(1, 2, 1025), (2, 4, 2048)]:
    margins = []
    for h in range(lo, hi + 1):
        rank = max(2, 1 + (h - 1 + 7) // 8 if pivots == 1 else (h + 7) // 8)
        one = 4001 * h - (8002 - 6144) * pivots
        two = 6144 * (1 if pivots == 1 else h // 2)
        margin = 32767 * rank - max(one + 4096, two + 8192)
        assert margin >= 1138
        margins.append((margin, h))
    print(pivots, "common pivots, minimum bits and total rank", min(margins))
assert F(3, 2**1138) < F(1, 2**1136)
for n in (4, 5, 6):
    limit = min(1135, 3314 - 512 * n)
    bound = F(1, 2**1136) + 2 * 4096 * 2 ** (512 * n) * F(2**19, q) ** 256
    assert bound < F(1, 2**limit)
    print(n, "earlier rows, bits", limit)
