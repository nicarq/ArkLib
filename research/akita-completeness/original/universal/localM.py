from fractions import Fraction

assert __debug__
q = 2**32 - 99
Q = q**4
assert 32 * 128 * 4 == 16384
assert 32 * 4 * 128 == 1024 * 128 // 8
for b in [4, 5]:
    target = set()
    for s in range(32):
        for t in range(4):
            for a in range(8):
                j = 32 * s + 16 * (t // 2) + 2 * a + t % 2
                target.add(j)
                for i in (0, 127):
                    k = 128 * j + i
                    assert (k // 2048) * 256 + k % 256 == s * 512 + t * 128 + i
                    assert (k // 256) % 8 == a
    assert target == set(range(1024))
windows = set(range(4)) | set(range(39, 64))
for t in range(20, 29):
    available = sorted(j for j in windows if (64 * 18 + j - 988) // 8 == t)
    assert (len(available) >= 4) == (t in (20, 25, 26, 27, 28))
    if len(available) >= 4:
        print("raw window", t, available[:4])
assert all(
    (64 * 18 + j - 988) // 8 in (20, 28) for j in list(range(4)) + list(range(60, 64))
)
assert 2 * 15**2 < q
assert q**1024 > 2 ** (8 * 3200 + 2048 + 5100)
for n in [64, 128, 256]:
    cost = Fraction(256 // n * (n * 12) ** 4, Q)
    assert cost < Fraction(1, 2 ** {64: 87, 128: 84, 256: 81}[n])
    print(
        "stack",
        4 * n,
        "leading degree",
        n * 12,
        "log2 cost below",
        -{64: 87, 128: 84, 256: 81}[n],
    )
assert 4 * 128 * 32 * 8 == 1024 * 128
assert 4096 * 12 < q
