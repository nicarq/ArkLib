import itertools
from fractions import Fraction as F
from math import comb

assert __debug__
q = 2**32 - 99
D = 2048
assert q**D > 2**65535
assert 2 * 2048**2 < q and 2 * 32**2 < q
assert 31**2 < 2**10
assert 2 * 44**2 < q
p = F(31, 128)
b = [F(comb(i, i // 2), 2**i) for i in range(45)]
assert all(x >= y for x, y in itertools.pairwise(b))
atom = sum(comb(44, i) * p**i * (1 - p) ** (44 - i) * b[i] for i in range(45))
singular = F(comb(128, 31), 2**98) ** 44 * atom**128
assert singular < F(1, 2**236)
for start in (0, 1, 2):
    c0 = 22 * start
    for a in range(11):
        for i in range(3):
            j = 3 * (a + c0) + i - 64 * start
            assert 0 <= j < 64
            for u in range(3 - start):
                c, h = divmod(64 * (start + u) + j, 3)
                assert c < 128
                assert (c, h) == (a + c0 + 21 * u + (i + u) // 3, (i + u) % 3)
                phase = a - u + (i + u) // 3
                assert (c - c0 - phase) % 11 == 0
                if u:
                    assert phase < a or (phase == a and h < i)
                    if phase < 0:
                        assert (u == 1 and phase == -1 and h in (1, 2)) or (
                            u == 2 and (phase == -1 or (phase == -2 and h == 2))
                        )
assert 2 * 2047 <= 4095 < 2 * 2048
assert 65535 - 2048 * 2 - 2 * 2048 * 4 - 4095 * 10 > 4000
assert 65535 - 2048 * 3 - 4 * 2048 * 4 - 2047 * 10 > 6000
assert 65535 - 2048 * 6 - 4 * 2048 * 4 - 4095 * 4 > 4000
assert 4096 * (singular + 40 * F(1, 2**645) + 6 * 24 * F(1, 2**4000)) < F(1, 2**223)
print("proper mode and constant mode, recurrence and all dual costs checked")
