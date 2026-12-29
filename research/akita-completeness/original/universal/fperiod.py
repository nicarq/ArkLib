assert __debug__
from fractions import Fraction as F

q = 2**32 - 99
for p in (1, 2, 4):
    assert 512 % p == 660 % (5 * p) == 120 % (30 * p) == 15 * 256 % (30 * p) == 0
    assert all((k + 120) % (30 * p) == k % (30 * p) for k in range(120))
J = [*range(88, 96), *range(104, 120)]
assert len(J) - len({j % 11 for j in J}) == 13
assert len({(j + s * 8) % 88 for j in J for s in (55, 82)}) == 2 * len(J)
extra = [(j + 120 + s * 8) % 88 for j in J if j + 120 < 216 for s in (55, 82)]
assert not set(extra) & {(j + s * 8) % 88 for j in J for s in (55, 82)}
assert all(j + 120 >= 224 or j + 120 < 216 for j in J)
assert 104 * 256 - 2 * (511 + 1280) >= 90 * 256
d = 2047 + 511 + 1022 + 1280
assert (80 - 26) * 2048 - 16 * d >= 128 * 256
assert (80 - 26) * 8 * 64 - d >= 350 * 64
assert 4 * (80 * 8 * 128 - 26 * 2048 - d) - 32 * 1022 > 50000
a = F(q**3, 16**90)
b = F(q**3, 16**76)
price = 2 * a / (1 - a) + 2 * b**64 / (1 - b) + F(q**1022, 16 ** (76 * 256))
assert 8 * 2 * 2 * price + F(1, 2**3067) < F(1, 2**257)
sets = [list(range(32, 120))]
for lo in (0, 128):
    sets.append(
        [j for j in range(lo, lo + 128) if j % 8 >= 4 and not 14 <= j % 64 < 22]
    )
sets.append(
    [
        j
        for j in range(4, 256)
        if not 40 <= j < 88 and not 216 <= j < 224 and j % 4 >= 2 and not 128 <= j < 195
    ]
)
sets.append(
    [
        j
        for j in range(32, 256)
        if not 80 <= j < 88 and not 216 <= j < 224 and not 36 <= j % 64 < 44
    ]
)
sets.append(
    [
        j
        for j in range(32, 256)
        if j % 64 not in [*range(22, 26), *range(27, 43), *range(47, 53)]
    ]
)
for k, J in enumerate(sets):
    split = int(k >= 3)
    e = [(j % 30, 30 + j % 11 + 11 * (j // 128) * split) for j in J]
    assert len(J) >= 26 + 11 * split
    vertices = {0}
    for _ in range(52):
        for a, b in e:
            if a in vertices or b in vertices:
                vertices.update((a, b))
    assert len(vertices) == 41 + 11 * split
print(
    "One, two or four repeated packets. Six correction sets and two formal projection tests checked."
)
