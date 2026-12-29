from fractions import Fraction as F

assert __debug__
q = 2**32 - 99
pairs = {(j % 11, (j + 30) % 11) for j in range(32, 226)}
assert len(pairs) == 11
assert len({(30 * i) % 11 for i in range(11)}) == 11
assert all(j + 275 < 1408 and j + 275 >= 256 for j in range(32, 256))
assert all((1024 * 23 + j - 15808) // 128 == 66 for j in range(704, 832))
for j in range(64):
    assert all(
        (1024 * r + j - 15808) // 128 == 68 + 8 * (r - 24) for r in range(24, 30)
    )
    assert all((1024 * r + j - 15808) // 128 <= 60 for r in range(16, 24))
assert all((1024 * 22 + j - 15808) // 128 < 60 for j in range(704, 832))
assert len({(256 * (68 + 8 * i) - 16768) % 11 for i in range(11)}) == 11
assert 14 * F(5 * 8**9, q) ** 256 < F(1, 2**680)
assert F(2**32, q) ** (6 * 2048) < 2
assert 14 * 2 * F(1, 2 ** (512 * (64 - 29))) < F(1, 2**17000)
print("all seven late intrinsic increments below 2^-679")
