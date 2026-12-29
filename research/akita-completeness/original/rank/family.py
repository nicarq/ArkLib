from fractions import Fraction as F
from math import comb

assert __debug__
q = 2**32 - 99


def rng(a, b):
    return set(range(a, b))


def u(n):
    return F(1, 2**n)


even = {j for j in rng(32, 126) | rng(220, 252) if j % 2 == 0}
oddD = {2 * t + 1 for t in range(66, 109) if t != 76}
JA = list(range(33, 40, 2)) + list(range(81, 92, 2))
occ = {j for j in range(33, 126, 2)} - set(JA)
oddZ = set(sorted(occ)[:21])
R = even | oddZ | oddD
L = rng(32, 252) - R - set(JA) - {152, 153}
assert len(JA) == 10 and len(R) == 126 and len(L) == 82
assert len(oddD) == 42 and len(oddZ) == 21
assert not (L | R) & {152, 153}
assert {110 * t // 4 + j // 8 for j in JA for t in range(4)} <= set(range(4, 60)) | set(
    range(65, 109)
)
assert min(JA) >= 32
assert comb(64, 31) * comb(33, 10) >= 2**87
assigned = {}
for r in range(3):
    cols = sorted(c for c in even if (r * 256 + c) % 6 == 0)
    block = [t for t in range(4, 60) if t % 3 == r]
    print("support class", r, len(cols), len(block))
    assert len(cols) >= len(block) + 2
    for t, c in zip([t for t in block if t < 35], cols):
        assert c < 126
        k = (256 * t + c) // 6
        assert 5 <= k < 1489
        assigned[t] = k
assert len(assigned) == 31
print("native columns", sorted(assigned.values()))
assert 1489 * 6 // 256 == 34 and 1489 * 6 % 256 == 230 and 1536 * 6 == 36 * 256
assert 35 * 256 % 6 != 0
print("J big", JA, "oddZ", sorted(oddZ), "L count", len(L))
assert (len(oddD) * 1024 - 511) >= 17408 and (len(oddZ) * 1024 - 511) >= 19456
assert (len(oddD) * 2048 - 511) >= 33792 and (len(oddZ) * 2048 - 511) >= 35840
assert (126 - 1 - 56 - 43) * 1024 - 511 >= 17408
for i in range(8):
    tops = sum(((76 * 256 + c - 16768) * 8 + i) % 11 == 10 for c in L)
    assert (len(L) - tops) * 8 + tops * 6 >= 600
for b in range(65, 110):
    js = R if b not in [65, 109, 76] else ({65: oddD, 109: oddZ, 76: L}[b])
    for j in js:
        for i in range(8):
            h = ((b * 256 + j - 16768) * 8 + i) // 11
            assert (h * 11) // 8 + 16768 >= max(16768, b * 256)
            assert (h * 11 + 10) // 8 + 16768 < min(28032, 256 * (b + 1))
assert pow(q, 4, 16) == 1 and pow(q, 2, 16) not in [1, 15]


def small(n):
    return F(comb(n, n // 2), 2**n)


assert (256 - 8) * 16 // 2 // 8 >= 240
assert 240 * 128 // 11 >= 2792
for j in range(4, 252):
    for i in range(8):
        p = j * 8 + i
        assert p >= 10 and p < 256 * 8 - 10
E = F(4 * comb(12, 2), q**8) + F(comb(6, 4), q**8)
U = 2 * small(120) ** 42 + small(120) ** (16 * 3) + 255 * small(2792) ** 39
assert E < u(246) and U < u(157)
assert 2 * (E + U + 24 * 2 * u(3 * 128)) + u(152) < u(151)
print("D1 loss", float(E + U))
