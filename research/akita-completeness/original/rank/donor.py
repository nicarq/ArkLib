from fractions import Fraction as F


def col(a, b):
    return set(range(a, b))


D = 2048
q = 2**32 - 99
assert pow(q, 1024, 4096) == 1 and pow(q, 512, 4096) != 1
assert (F(5, 4)) ** 3 < 2
assert 2 * 1024 * D * 99 < 2**32 and 2 * 110 * D * 99 < 2**32
R0 = col(32, 126)
R1 = col(220, 252)
R = R0 | R1
L = col(141, 152) | col(154, 220)
J = col(1040, 1120)
Jbig = {j // 8 for j in J}
assert len(Jbig) == 10 and not (Jbig & L or Jbig & R or R & L)
assert len(R) == 126 and len(L) == 77
assert not {2 * 76, 2 * 76 + 1} & (R | L)
assert all(j // 2 < 65 or j // 2 >= 110 for j in R)
assert 16768 == 65 * 256 + 128 and 28032 == 109 * 256 + 128


def group(b, c, i):
    return ((b * 256 + c - 16768) * 8 + i) // 11


for b in range(65, 110):
    W = R1 if b == 65 else R0 if b == 109 else L if b == 76 else R
    groups = {group(b, j, i) for j in W for i in range(8)}
    for h in groups:
        assert (h * 11) // 8 + 16768 >= max(16768, 256 * b)
        assert (h * 11 + 10) // 8 + 16768 < min(28032, 256 * (b + 1))
    if b == 76:
        for i in range(8):
            assert sum(((b * 256 + j - 16768) * 8 + i) % 11 == 10 for j in W) == 7
for a, b in [
    (17408, 33792),
    (19456 - 2048, 35840 - 2048),
    (18 * 1024 - 511, 18 * 2048 - 511),
]:
    assert 2 * a - 32 * 1024 >= 2048 and 2 * b - 32 * 2048 >= 2048
for r in range(1, 2049):
    assert (70 * 8 + 7 * 6) * r // 3 >= 200 * r
    assert 200 * r - 32 * (2 * r - 1) >= 168 + 136 * (r - 1)
sel = sorted({110 * t // 4 + j // 64 for j in J for t in range(4)})
assert sel == [16, 17, 43, 44, 71, 72, 98, 99]
for b in range(16, 29):
    cells = range(b * 1024 - 15808, (b + 1) * 1024 - 15808)
    assert sorted({j // 128 for j in cells}) == list(range(8 * b - 124, 8 * b - 115))
    print(b, min(cells) // 128, max(cells) // 128)
p = (
    F(1, 2**969)
    + 2 * (44 * 3 * F(1, 2**2048) + 4096 * 4 * F(1, 2**168) / (1 - F(1, 2**136)))
    + F(2, 2**188)
)
assert p < F(1, 2**152)
print("joint exception", float(p))
