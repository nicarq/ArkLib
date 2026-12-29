from fractions import Fraction

assert __debug__
q = 2**32 - 99
peers = list(range(5, 102, 8))
assert len(peers) == 13
for r, t in zip(range(16, 30), peers + [109]):
    assert {(1024 * r + j - 15808) // 128 for j in range(64, 192)} == {t}
assert 128 + ((50688 + 65536 + 8192 + 2816 + 8192 + 1408 + 2047) // 2048) == 195
assert 50688 <= 2048 * (153 - 128) < 2048 * (184 - 128) <= 50688 + 65536
assert all(
    len({(j // 256) for j in range(6 * i, 6 * i + 6)} & set(peers)) <= 1
    for i in range(2560)
)
assert all(
    len({(j // 256) for j in range(16768 + 11 * i, 16768 + 11 * (i + 1))} & set(peers))
    <= 1
    for i in range(1024)
)
assert 6 * 6144 <= 42000 and 6 * 256 <= 7500
pure = Fraction(1, 2**1136) + 2 * 2**7500 * Fraction(2, q) ** 256
defect = Fraction(2 ** (42000 + 6144), q**1512 - 1)
rank = 2048 - 1512 + 1
row = 2 * Fraction(2 ** (512 * 29), q**rank)
assert pure + defect + row < Fraction(1, 2**210)
print("last intrinsic increment below 2^-210")
