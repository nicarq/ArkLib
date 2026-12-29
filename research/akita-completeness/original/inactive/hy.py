from fractions import Fraction as F
from functools import lru_cache

import qone

assert __debug__
q = 2**32 - 99
eta = F(2**32, q)
qone.deficiency = lru_cache(None)(qone.deficiency)


def residual(groups, k):
    a = [F(0)] * 255 + [F(1)]
    for n in groups:
        a = qone.advance(a, n)
    return sum(a[k:])


def combined(r, s):
    return 48 * r + 32 * max(0, s - r) + 32 * max(0, s - max(0, r - 64))


def run():
    assert 192 + 32 + 128 + 64 + 16 + 256 + 64 == 752
    assert 109 * 2048 * 8 // 2048 == 872
    assert 109 * 512 * 8 // 2048 == 218
    assert (109 - 110 * 3 // 4) * 8 == 216
    assert {(256 + bit * 256 - 1) // 2048 for bit in range(16, 32)} == {2, 3}
    assert all(
        sum((64 * j + t >= 128 - r or t >= 64 - s) for j in range(2) for t in range(64))
        * 32
        + 16 * r
        == combined(r, s)
        for r in range(1, 128)
        for s in range(64)
    )
    anchor_v = F(1, 2**1136) + eta**256 * (F(q**128, 2**7424) + F(2 * q**64, 2**3712))
    prior = F(2 * 2**256, q**256) + F(q**256 * 2**8192, q**2048)
    pure = F(1, 2**128) + F(127, 2**55)
    slope = F(2**29, q) ** 32 + F(11, q**4) + F(2, q)
    yp = residual([4] * 5 + [6], 10)
    hp = residual([4] * 6 + [5] * 6, 2)
    y = prior + eta**256 * (
        yp + sum(F(q ** (r - 1), 2 ** (44 * r - 9)) for r in range(1, 128))
    )
    direct = eta**256 * hp + F(2**16, q)
    both = eta**384 * sum(
        F(q ** (r + s - 1), 2 ** combined(r, s))
        for r in range(1, 128)
        for s in range(64)
    )
    h = slope + eta**256 * pure + max(direct, both)
    total = anchor_v + y + h
    print("Y, H, both slot case, total", *(float(x) for x in (y, h, both, total)))
    assert total < F(16, 10**6)
    assert y < F(6, 10**10)


if __name__ == "__main__":
    run()
