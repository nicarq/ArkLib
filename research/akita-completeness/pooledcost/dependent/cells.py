from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import ceil, comb, isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "coupled/middle"))
from angles import C, R, exp_minus, up

Q = 2**32 - 99
SCALE = 2**800
DENSITY = F(2**32, Q) ** 512
EXTRA = F(10**18 + 1, 10**18)


def check_layout():
    for c in range(256):
        hits = [
            (row, *divmod(256 * row + c - 16768, 11))
            for row in range(110)
            if 16768 <= 256 * row + c < 16768 + 1024 * 11
        ]
        assert len(hits) == 44 and len({row for row, i, k in hits}) == 44
        assert Counter(k for row, i, k in hits) == {k: 4 for k in range(11)}
    chunks = 0
    for u in range(11):
        planes = [(8 * u + x) % 11 for x in range(8)]
        if 10 not in planes:
            continue
        chunks += 1
        a = 16 * planes.index(10)
        for k in range(16):
            start = a + 16
            shifts = [(8 * k - s) % 128 for s in range(start, start + 105)]
            assert len(set(shifts) - {126, 127}) >= 103
            for shift in shifts:
                for j in range(8):
                    assert (8 * k + j - shift) % 128 not in range(a, a + 16)
    assert chunks == 8
    print(
        "columns, active capacity, slots with a top and slots without", 256, 44, 32, 12
    )


@cache
def power_mass(t):
    v = 0
    for z in range(16):
        k = sum(C[(16 * z * (i - j)) % 256] + 1 for i in range(8) for j in range(8))
        v += min(R, isqrt(up(k * R, 64)) + 1) ** t
    return F(v, R**t)


def envelope(h):
    f = [
        exp_minus(185 * h * (R - min(R, C[i * 16] + 1)), 1000 * R)[1] for i in range(16)
    ]
    q = {
        k: max(F(sum(f[i :: 16 // k]), k * R) for i in range(16 // k))
        for k in (2, 4, 8, 16)
    }
    top = F(
        max(
            sum(f[(i + u * j) % 16] for u in range(4))
            for j in range(1, 16)
            for i in range(16)
        ),
        4 * R,
    )
    return q, top


def combined(h, plain, upper):
    p = ceil(SCALE * min(1, plain))
    r = ceil(SCALE * min(1, upper))
    n = min(h, 32) if p <= r else max(0, h - 12)
    value = p ** (h - n) * r**n
    i = (value.bit_length() - 1) // h
    lo, hi = 1 << i, 1 << (i + 1)
    while hi - lo > 1 << max(i - 48, 0):
        mid = (lo + hi) // 2
        if mid**h >= value:
            hi = mid
        else:
            lo = mid
    assert hi**h >= value
    return min(1, 2 * DENSITY * EXTRA**h * F(hi, SCALE))


def classes(h):
    q, top = envelope(h)
    basic = {k: q[k] ** 121 for k in q}
    for k in (2, 4, 8):
        count = k**128 - (k // 2) ** 128
        yield k, count, combined(h, basic[k], basic[k] * (2**16 if k == 8 else 1))
    for t in range(1, 17):
        base = comb(16, t) * (2**32 - 2**24) ** t
        n = 16 - t
        factor = power_mass(t) * q[16]
        p = min(factor**121, basic[16] * 2**121)
        r = min(factor**103 * top**14, basic[16] * 2**137)
        for k, v in ((8, 4), (4, 2), (2, 0)):
            count = base * (k ** (8 * n) - v ** (8 * n))
            if v == 0:
                count = base * k ** (8 * n)
            if not count:
                continue
            yield (
                (16, t, k),
                count,
                combined(
                    h, min(p, basic[k]), min(r, basic[k] * (2**16 if k == 8 else 1))
                )
                if k != 2
                else combined(h, p, r),
            )


def bits(v):
    b = v.denominator.bit_length() - v.numerator.bit_length()
    return b - int(v * F(2) ** b > 1)


BOUNDS = {28: 6, 29: 9, 30: 12, 32: 17, 34: 25, 36: 32, 38: 38, 40: 44, 42: 50, 44: 55}


def certify():
    check_layout()
    for h, required in BOUNDS.items():
        data = list(classes(h))
        assert sum(n for key, n, p in data) == 2**512 - 1
        bins = Counter()
        for key, n, p in data:
            bins[key[0] if isinstance(key, tuple) else key] += n * p * p
        v = sum(bins.values())
        assert v < F(1, 2 ** (2 * required))
        print(
            "slots, bits for orders 2,4,8,16 and combined",
            h,
            *[bits(x) // 2 for x in bins.values()],
            bits(v) // 2,
        )


if __name__ == "__main__":
    certify()
