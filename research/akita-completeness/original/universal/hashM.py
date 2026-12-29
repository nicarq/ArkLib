from fractions import Fraction

assert __debug__
q = 2**32 - 99
M = set(range(208, 224))
C = {(512 * r + j) // 3 for r in range(6) for j in M}
assert len(C) == 36
V = {(1024 * r + c) // 48 for c in C for r in range(12)} | set(range(128, 150))
assert len(V) == 88
W = set(range(256)) - V
assert {(1024 * 6 + c) // 48 for c in range(1024)} == set(range(128, 150))
for j in M:
    assert (512 * 6 + j - 3072) // 8 in (26, 27)
    assert [divmod((512 * r + j - 3312) // 8, 10) for r in range(7, 11)] == [
        (6, (j - 208) // 8),
        (12, 4 + (j - 208) // 8),
        (18, 8 + (j - 208) // 8),
        (25, 2 + (j - 208) // 8),
    ]
    assert 5840 <= 512 * 11 + j < 5872
assert 5712 + 2 * 64 == 5840 and 64 * 128 == 4 * 2048
opening = {
    (u * 1024 + j - 12288) // 32
    for u in range(12, 16)
    for j in C
    if u * 1024 + j < 15808
}
assert opening.isdisjoint({80, 96})
x2 = {1024 * r + c for r in range(30) for c in C}
assert x2.isdisjoint(range(15808 + 128 * 80, 15808 + 128 * 81))
assert x2.isdisjoint(range(29888, 29920))
assert x2.isdisjoint(range(30112, 30128))
assert x2.isdisjoint(range(30384, 30448))
assert x2.isdisjoint(range(30456, 30536))
assert {i - 29 * 1024 for i in x2 if i >= 29888} == set().union(
    *(set(range(k, k + 6)) for k in [240, 410, 581, 752, 922])
)
assert x2.isdisjoint(range(30048 + 32, 30048 + 48))
assert not set(range(15808 + 128 * 80, 15808 + 128 * 81)) & set(
    range(26 * 1024, 28 * 1024)
)
assert (15808 + 128 * 80 - 25 * 1024) // 16 == 28
keysets = [set(range(64 * b + 28, 64 * b + 36)) for b in [2, 3]] + [
    set(range(8 * (80 - 55), 8 * (81 - 55)))
]
assert len(set.union(*keysets)) == 24 and max(set.union(*keysets)) < 256
assert 2 * 30**2 < q
anchor = 96
blocks = {((256 * anchor + c - 16768) * 8 + j) // 88 for c in W for j in range(8)}
assert min(blocks) >= 640
maximum = max(
    sum((8 * (256 * anchor + c - 16768) + j) % 11 == 10 for c in W) for j in range(8)
)
print("anchor blocks", sorted(blocks), "maximum tops", maximum)
exponent = (8 * len(W) - 2 * maximum) // 3 - 64
assert exponent >= 372
assert 2 * len(blocks) * 2048 * 99 < 2**32
assert 4 * Fraction(1, 2**exponent - 1) < Fraction(1, 2**368)
groups = set()
for g in range(8192):
    cols = {(16768 + (11 * g + k) // 8) - 80 * 256 for k in range(11)}
    if cols <= W:
        groups.add(g)
assert len(groups) == 62
assert {g // 8 for g in groups} <= set(range(320, 384))
print("80 native blocks", sorted({g // 8 for g in groups}), "groups", len(groups))
assert len(groups) * 256 - 2558 - 256 > 2048 + 1024
assert q ** (2048 - 512) > 2**48000
assert Fraction(1, 2**737) + Fraction(1, 2**184) + Fraction(2, 2**15000) < Fraction(
    1, 2**183
)
