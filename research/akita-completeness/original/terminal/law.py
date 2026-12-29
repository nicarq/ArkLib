from fractions import Fraction as F
from functools import cache
from math import ceil, comb, factorial, isqrt, log, log2

assert __debug__
p = 2**32 - 99
Q = p**4
rr = F(2**32, p)


def sqrt_up(x):
    return F(isqrt(x * 2**3200 // 1) + 1, 2**1600)


@cache
def rec(x, k, a=20):
    if len(x) == 1:
        return F(1, 2 ** (a * k)) if x[0] else F(1)
    left, right = x[: len(x) // 2], x[len(x) // 2 :]
    if not any(left):
        return rec(right, k, a)
    if not any(right):
        return rec(left, k, a)
    h = sqrt_up(rec(left, 2 * k, a) * rec(right, 2 * k, a))
    if k > 1:
        h += (
            comb(k, 2)
            * F(1, 2**127)
            * sqrt_up(rec(left, k - 1, a) * rec(right, k - 1, a))
        )
    return h


def one(row, axis=-1, z=0):
    normal = (axis, z) != (6, 0)
    start, end = (
        [(578, 638), (704, 764), (836, 896)]
        if normal
        else [(560, 578), (686, 704), (812, 836)]
    )[row - 4]
    assert (start - 560) % 6 == (end - 560) % 6 == 0
    assert row == start // 128 == (end - 1) // 128
    chosen = [i for i in range(start, end) if (i - 560) % 6 < 4]
    target = range(64, 128) if normal else range(48, 64)
    live = [j for j in target if axis == -1 or j >> axis & 1 == z]
    cells = tuple(int(128 * row + j in chosen) for j in live)
    assert len(cells) in (16, 32, 64)
    lost = (Q - 1) * F(Q - 1, Q - 2) ** 6 * rec(cells, 1)
    return lost


def score():
    assert F(Q, (Q - 1) ** 2) < F(1, 2**127)
    assert (F(1, 64) + F(63, 64 * 64)) ** 4 < F(1, 2**20)
    for r in [4, 5, 6]:
        print(
            "row, regular, one lower degenerate, lost top face",
            r,
            *[
                round(-log2(x), 4)
                for x in [
                    one(r),
                    max(one(r, i, z) for z in range(2) for i in range(6)),
                    one(r, 6),
                ]
            ],
        )
        assert one(r) < F(1, 2**165)
        assert one(r, 6, 1) == one(r)
        assert max(one(r, i, z) for z in range(2) for i in range(6)) < F(1, 2**88)
        assert one(r, 6) < F(1, 2**45)
    assert (
        96 * 2**12 * (F(1, 2**165) * (1 + F(1, Q)) + F(12, Q * 2**88) + F(1, Q * 2**45))
        + comb(7, 2) * F(4, Q**2)
    ) < F(1, 2**146)


def small(x):
    assert 0 <= x <= 2
    z = sum(x**i / factorial(i) for i in range(36))
    return z, z + 2 * x**36 / factorial(36)


def exp(x, upper):
    n = max(1, ceil(x))
    t = small(x / n)[upper]
    y = F(ceil(t * 10**32) if upper else int(t * 10**32), 10**32)
    return y**n


def image(t, hi):
    def avg(seq):
        x = sum(small(t * n * n)[hi] for n in seq) / len(seq)
        return F(ceil(x * 10**32) if hi else int(x * 10**32), 10**32)

    return avg(range(-32, 32)) ** 5 * avg([0, 1, 1, 2])


def moment(step):
    s = F(step, 10**6)
    lo = [image(i * s, False) for i in (1, 2)]
    hi = [image(i * s, True) for i in (3, 6, 12)]
    for i in range(2):
        assert (rr * hi[i + 1] / image((i + 1) * 3 * s, False) ** 2) ** 8 < 9
    assert 2 * 16 * 3 < 2**12
    assert F(1, 3) * 3 * sqrt_up(48 * F(3, 2**12)) < F(19, 100)
    base = lo[0] ** 32 * lo[1] ** 96
    high = hi[0] ** 32 * hi[1] ** 96
    extra = F("6.5") if step == 103 else F("2.17")
    print(
        step,
        "extra",
        log(high) - 3 * log(base),
        "fixed 4 benchmark",
        (4 * log(base) + 0.2) / float(s),
    )
    assert high < base**3 * exp(extra, False)
    fixed = 1577000
    print("fixed excess", float(s * fixed) - 4 * log(base))
    assert exp(s * fixed, True) < base**4 * exp(
        F(".55") if step == 103 else F("3"), False
    )
    return base


if __name__ == "__main__":
    score()
    for s in (103, 60):
        moment(s)


def assemble():
    s = F(96) + F(735 + 685 + 681, 300) - F("6.50") - F(".19") - F(".55")
    t = F(8157 + 8107 + 7189, 300) - F("2.17") - F(".19") - 3
    price = F(1, 2**146) + 1 / exp(s, False) + 1 / (Q * exp(t, False))
    assert price < F(1, 2**138)
    print(
        "regular exponent, degenerate exponent, fraction of budget",
        float(s),
        float(t),
        float(price * 2**138),
    )


if __name__ == "__main__":
    assemble()
