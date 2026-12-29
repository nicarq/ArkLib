from fractions import Fraction as F

q = 2**32 - 99
assert __debug__
W = {5 * r + k for r in range(23, 30) for k in range(2, 5)}
assert len(W) == 21 and W <= set(range(64, 192))
assert {2 * j + t for j in W for t in range(2)} == {
    10 * r + b for r in range(23, 30) for b in range(4, 10)
}
d = 2047 * 2 + 511 + 2044 + 60 * 128
for s in (1, 2):
    rank = (42 - 13) * 512 * s - d
    assert (8 // s) * rank - 2048 * s >= 2100
assert set(range(11)) == {i % 11 for i in set(range(64, 192)) - W}
assert F(2**32, q) ** (42 * 128) < F(1001, 1000)

low = {j for j in range(16, 256) if j % 64 < 60 and not 26 <= j < 30}
safe = {j for j in low if not 40 <= j < 88 and not 216 <= j < 224}
for w, delta in ((2, 460), (3, 1200)):
    C = {j for j in safe if j % 8 not in set(range(w)) | set(range(4, 4 + w))}
    print("C", w, len(C))
    for b in range(4):
        J = {j for j in safe if j // 64 == b and j % 8 < w}
        print("J", b, len(J))
C23 = {j for j in low if not 36 <= j % 64 < 44 and j // 8 not in (10, 27)}
print("C23", len(C23))
assert {j for j in low if j < 30} == set(range(16, 26))
assert all(
    (16 * j + t - 240) // 8 in range(2, 22) for j in range(16, 26) for t in range(16)
)
for w, n, delta in ((2, 6, 460), (3, 8, 960)):
    assert all(
        len([j for j in safe if j // 64 == b and j % 8 < w]) >= n for b in range(4)
    )
    for s in (1, 2):
        assert (8 // s) * (n * 1024 * s - 1022 - 15 * 128) - 32 * (
            delta + 5 * 64 * s
        ) >= 650
assert len(C23) == 172
C29 = {
    j
    for j in low
    if j % 64 not in set(range(22, 26)) | set(range(27, 43)) | set(range(47, 53))
}
assert len(C29) == 119
for b in range(4):
    raw = {436 + 8 * i + j for i in range(32) for j in range(4)}
    J = {j for j in raw if 64 * b + j // 16 in low}
    assert len(J) == (104 if b == 0 else 128)
    for s in (1, 2):
        assert len(J) * 64 * s - 1022 - (24 if b == 0 else 27) * 128 - 2048 * s >= 514
assert F(2**14, 2**514) + F(1, 2**155) + F(2**14, 2**2100) < F(1, 2**154)
print("held D2, B2 checked")
