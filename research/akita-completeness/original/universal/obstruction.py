import sys
from fractions import Fraction as Q
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))

from certificate import P, cos_range, exp_up

assert __debug__
CAP = 108
D = Q(49, 50)


def signed_sites(m):
    target = 31 * m
    size = 136 * m
    mask = (1 << (size * (CAP + 1))) - 1
    assert 2**size > comb(126 * m, target) << target
    letters = [
        [
            (u * u * size, comb(m, k) * comb(k, (k + u) // 2) * (1 + (u > 0)))
            for u in range(k % 2, min(k, 2) + 1, 2)
        ]
        for k in range(m + 1)
    ]
    a = [1] + [0] * target
    for i in range(126):
        for t in range(
            min((i + 1) * m, target), max(0, target - (125 - i) * m) - 1, -1
        ):
            a[t] = (
                sum(
                    (a[t - k] * b) << shift
                    for k in range(min(m, t) + 1)
                    for shift, b in letters[k]
                )
                & mask
            )
    return [(a[target] >> (size * i)) & ((1 << size) - 1) for i in range(CAP + 1)]


def count():
    assert comb(126, 31) <= 2**98
    assert sum(D ** (i * i) for i in range(-126, 127)) < 13
    assert D**24 * 22 > 13 and 31 * (126 - 31) < 24 * 126
    a, b = signed_sites(7), signed_sites(5)
    n = sum(x * sum(b[: CAP + 1 - i]) for i, x in enumerate(a))
    assert n * 2**120 > 22**10 * 2 ** (129 * 12)
    return Q(n, 22**10 * 2 ** (129 * 12))


def placement():
    common = set(range(16, 23)) | set(range(24, 29))
    total = extra = skip = 0
    for a in range(8):
        t = [i for i in [*range(60), *range(65, 109)] if i % 8 == a]
        assert len(t) == 12 + (a < 4) + (1 <= a <= 4)
        for i in range(128):
            p = (448 + 128 * a + i) % 1024
            row = {(15808 + 128 * v + i) // 1024 for v in t}
            assert len(row) == len(t)
            w = 60 if (3 * p + 1) % 512 < 240 else 25
            if not common <= row:
                assert a == 4 and i < 64
                skip += w
                continue
            assert row - common <= {15, 23, 29}
            total += w
            extra += w * (len(row) - 12)
    assert total == extra == 40800 and skip == 1600
    assert [
        sum((1 + int(i % 4 != 0)) * (1 + int((i - d) % 64 >= 16)) for i in range(128))
        for d in range(128)
    ] == [392] * 128


def shift():
    v = (5, 8, 8, 5)
    cost = sum(x * x for x in v)
    f = [((((z + 8) // 16 + 8) % 16 - 8) ** 2) for z in range(256)]
    assert sum(f) == 256 * 43 // 2
    for h in (1, 2, 3):
        a = Q(sum(x * y for x, y in zip(v, v[h:])), cost)
        amplitude = Q(
            sum(x * cos_range(4 * h * (z + 128))[0] for z, x in enumerate(f)), 128 * P
        )
        assert amplitude > 0 and a > 0
        if h == 1:
            assert a > Q(808, 1000) and amplitude > Q(261, 10)
    c = Q(6539, 10**6)
    d = Q(76, 10**6)
    for i in range(1, 13):
        centered = Q(sum(cos_range(2 * i * x)[0] for x in range(-15, 16, 2)), 16 * P)
        phase = Q(cos_range(2 * i)[0], P)
        assert min(centered, phase) > 0
        if i <= 4:
            assert centered >= Q(exp_up(-c * i * i), P)
            assert phase >= Q(exp_up(-d * i * i), P)
    limit = Q(7, 4) * (31 + CAP) * (c + 2 * d)
    rise = Q(40800, 42400) * 224 * Q(808, 1000) * Q(261, 10) * Q(P, exp_up(limit))
    assert rise > 892
    return rise


def check():
    placement()
    masks = count()
    rise = shift()
    grids = (rise - 864) / (9520 - 864)
    assert masks * (rise - 884) / (9520 - 884) > Q(1, 2**130)
    assert grids > Q(1, 512)
    assert masks * grids > Q(1, 2**128)
    print(float(masks * 2**120), float(grids * 512), float(masks * grids * 2**128))


if __name__ == "__main__":
    check()
