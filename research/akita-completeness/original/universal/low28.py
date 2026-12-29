from fractions import Fraction as F

assert __debug__
q = 2**32 - 99
low = {j for j in range(16, 256) if j % 64 < 60}
safe = {j for j in low if not 40 <= j < 88 and not 216 <= j < 224}
C23 = {j for j in low if not 36 <= j % 64 < 44 and j // 8 not in (10, 27)}
C29 = {
    j
    for j in low
    if j % 64 not in set(range(22, 26)) | set(range(27, 43)) | set(range(47, 53))
}
assert max((64 * 22 + j % 64 - 988) // 8 for j in low) < 60
assert all((64 * 23 + j % 64 - 988) // 8 != 65 for j in C23)
assert all(j // 8 + 55 != 65 and j // 8 + 82 != 109 for j in C23)
assert all((64 * 23 + j - 988) // 8 == 65 for j in range(36, 44))
for b in range(4):
    assert all((64 * b + j) // 8 not in (10, 27) for j in range(36, 44))
letters29 = {436 + 8 * i + j for i in range(32) for j in range(4)}
assert len(letters29) == 128 and all(27 <= j // 16 < 43 for j in letters29)
assert len(C29) > 80
for width, defect in ((2, 460), (3, 1200)):
    offsets = set(range(width))
    varying = {4 + h for h in offsets}
    C = {j for j in safe if j % 8 not in offsets | varying}
    assert len(C) == (86 if width == 2 else 43)
    for b in range(4):
        J = {j for j in safe if j // 64 == b and j % 8 in offsets}
        assert len(J) >= 3 * width
        for h in offsets:
            idx = {(64 * 24 + j % 64 - 988) // 8 for j in J if j % 8 == h}
            assert len(idx) <= 8 and len({i % 11 for i in idx}) == len(idx)
        for j in C | J:
            assert j // 8 + 55 not in range(60, 66)
            assert j // 8 + 82 != 109 and j % 8 not in varying
            for r in range(24, 29):
                i = 64 * r + j % 64 - 988
                assert 66 <= i // 8 <= 108
                assert (i % 8 in varying) == (j in J)
    for s in (1, 2):
        margin = (8 // s) * (3 * width * 1024 * s - 1022 - 15 * 128) - 32 * (
            defect + 5 * 64 * s
        )
        assert margin >= 650
        print("interior", width, s, margin)
for s in (1, 2):
    margin = (8 // s) * (8 * 1024 * s - 1022 - 23 * 128) - 32 * (2048 - 1100 + 64 * s)
    assert margin >= 1300
    print("boundary", s, margin)
assert 128 * 64 - 1022 - 27 * 128 - 2048 > 1600
assert F(2**32, q) ** (11 * 2048) < 2
assert pow(q, 64, 11) != 1 and all(pow(q, 64 * k, 11) != 1 for k in range(1, 5))
assert F(2**14, 2**650) + F(1, 2**3066) < F(1, 2**630)
print("correction sizes", len(C23), len(C29))
