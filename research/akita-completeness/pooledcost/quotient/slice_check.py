from lift import src, Q
import sys
from functools import lru_cache
from fractions import Fraction as F
from math import ceil, comb, isqrt

sys.path.insert(0, str(src / "pooledcost/slice"))
import channel
from slot_bound import rank_mass, LOWER, TOP
from tailsingle import absolute, loss


def cells(b):
    start = 8 * 140 + 3 + 11 * b
    for c in sorted(set((start + j) // 8 for j in range(11))):
        n = sum((start + j) // 8 == c for j in range(11))
        a = max(0, start - 8 * c)
        assert 0 <= a < a + n <= 8
        for k in range(16):
            shifts = {(8 * k - s) % 128 for s in range(16 * a, 16 * (a + n) - 7)}
            assert len(shifts) == 16 * n - 7
            assert all(
                16 * a <= (8 * k + u - s) % 128 < 16 * (a + n)
                for s in shifts
                for u in range(8)
            )
        yield c, n, int((start + 10) // 8 == c)


def sqrtup(x):
    return F(isqrt(ceil(x * 2**192) - 1) + 1, 2**96) if x else F(0)


@lru_cache(None)
def budget(w, t):
    n = 16 * w - 7
    density = F(2**32, Q) ** 255
    outside = 128 - n
    factor = (
        sum(
            comb(outside, d) * sqrtup(comb(n, 31 - d))
            for d in range(min(31, outside) + 1)
        )
        / 2**98
    )

    def bias(j):
        a = (1 + LOWER ** (j - 1)) ** (16 * (w - t)) * (1 + TOP ** (j - 1)) ** (16 * t)
        return min(F(1), factor * sqrtup(a * density))

    eta = bias(16) + sum(
        min(F(1), comb(16, j) * rank_mass(8 * j)) * (bias(j) - bias(j + 1))
        for j in range(1, 16)
    )
    parity = factor * sqrtup(2**w * density)

    def norm(order):
        return sum(
            x * (loss(v, i) + sqrtup(parity if v >= 2 else eta))
            for v, row in enumerate(absolute(order))
            for i, x in enumerate(row)
            if i and x
        )

    result = F(ceil(10**6 * norm(1)), 10**6), ceil(norm(2))
    if w >= 3:
        _, u, v = channel.bounds(w, t)
        assert result == (F(u, 10**6), v)
    return result


def fee(a, b):
    return ceil(16 * 14246000 * (a**2 / 16 + F(b**2, 16 * 425 * (425**2 - 157352))))


if __name__ == "__main__":
    for b in range(8):
        for c, n, t in cells(b):
            if n < 2:
                continue
            x, y = budget(n, t)
            print(
                b,
                c,
                n,
                t,
                3 * c % 64,
                "gain",
                9520 - ceil(x + F(14336, 2**199)),
                "bounds",
                int(x * 10**6),
                y,
                "fee",
                fee(x, y),
            )
