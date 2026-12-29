from fractions import Fraction as F
from functools import cache

from spanrun import data

assert __debug__


@cache
def caps(t, axis, z):
    k = 0
    m = 0
    for j in range(24):
        for d in range(65):
            for delta in range(2):
                if d + delta > 64:
                    continue
                v = min(
                    data[60 * j + 30 * r + 10 + t - int(axis)][d + delta]
                    for r in range(2)
                )
                if d <= t + z + v:
                    k = max(k, v)
                    m = max(m, d)
    return k, m


for t in range(1, 10):
    print(t, caps(t, True, 0))
for e in range(3):
    for x in range(max(1, e), 10):
        for y in range(max(1, e), 10):
            for axis in (False, True):
                if (y == 9 or e == 2) and not axis:
                    continue
                kx, a = caps(x, True, 0)
                ky, b = caps(y, axis, 0)
                k = min(kx, ky)
                h = x + y - e
                if min(a, x + k) + min(b, y + k) < 8 * h:
                    continue
                assert e == x == y == 2 and a == b == 8
                for j in range(24):
                    for option in (10, 21):
                        assert (
                            min(data[60 * j + 30 * r + option][8] for r in range(2)) < 6
                        )
q = 2**32 - 99
c = F(sum((16 - abs(i)) ** 2 for i in range(-15, 16)), 16**4)
price = q * F(2**32, q) ** 4 * c**8
assert price**512 * 2**2048 < F(1, 2**336)
assert 48 * 2 * 512 * 64 * 9 * 512 < 2**34
assert F(48 * 2 * 512 * 64 * 9 * 512, 2**187) + F(48, 2**168) + F(1, 2**160) < F(
    1, 2**152
)
