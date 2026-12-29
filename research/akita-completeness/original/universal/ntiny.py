from collections import Counter
from fractions import Fraction as F

from nswap import LN, D, layout, log, whole


def geometry(k):
    mode, f, n, cons, r, h = layout(k)
    if 32 <= k < 64:
        assert (f, n, cons, r, h) == (17, 3, False, 4, 1)
        return (mode, 17, 4, False, 4, 0)
    if 240 <= k < 256 or 320 <= k < 328:
        assert (f, n, cons, r, h) == (16, 5, False, 4, 1)
        return (mode, 16, 5, True, 4, 0)
    return layout(k)


groups = Counter(map(geometry, range(512)))


def checks():
    q = 2**32 - 99
    assert 4 * (21 * 4 * 128 - 511) - 32 * 256 > 30000
    assert 2 * q**64 * F(1, 2 ** (64 * 64)) + q**128 * F(1, 2 ** (128 * 64)) < F(
        1, 2**2046
    )
    assert 60**2 >= 112 * 128 // 4
    assert F(60**2 - 53**2, 22000 - 4760) < F(340**2 - 320**2, 290000 - 22000)
    for d, m, k in ((128, 128, 118), (128, 64, 118), (64, 64, 54)):
        assert sum(q**i * F(1, 2 ** (i * m)) for i in range(d - k, d)) < F(1, 2**319)
        assert sum(
            q ** (i + 1 - (d - k)) * F(1, 2 ** (i * m)) for i in range(d - k, d)
        ) < F(1, 2**350)


def run():
    checks()
    print(groups, flush=True)
    for n in (15000, 20000, 12000, 16000, 10000, 24000, 11000, 13000):
        res = {
            k: whole(n, k) + (D(1) / 2**126 if n < 20000 else D(1) / 2**168)
            for k in groups
        }

        def bits(p):
            return int(-100 * log(p) / LN) - 1

        print(
            n,
            *map(bits, res.values()),
            "max",
            bits(sum(v * groups[k] for k, v in res.items())),
            "80",
            bits(sum(res[geometry((171 * (j - 2)) % 512)] for j in range(80))),
            flush=True,
        )


if __name__ == "__main__":
    run()
