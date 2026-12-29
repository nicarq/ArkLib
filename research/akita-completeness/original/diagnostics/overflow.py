"""Check the lower bound for an actual first moment of L3 overflows."""

from fractions import Fraction as F
from math import comb

assert __debug__


def _tail(w, m):
    n = w - 4 * m
    h = n + 2 * m
    a = [1]
    for k in range(h):
        value = (
            (n - k) * a[k]
            + (2 * m - k + 1) * (a[k - 1] if k else 0)
            + (h - k + 2) * (a[k - 2] if k >= 2 else 0)
        )
        v, r = divmod(value, k + 1)
        assert r == 0 and v > 0
        a.append(v)
    assert a == a[::-1] and sum(a) == 2 ** (n + m)
    b = [0] * (h + 2)
    for j in range(h, -1, -1):
        b[j] = a[j] + b[j + 1]
    return b, n + m, h


def _scalar():
    assert 2 * 7 * 31 * 16 + 310 + 33 <= 7500
    checks = 0
    for w in range(155, 311):
        t = 4 * w - 1085
        constant = -2240000 + 149000 * t - 375 * t * t
        rhs = [(d, constant + 1304 * d * d) for d in range(1 - w % 2, 1501, 2)]
        for m in range((w - 155) // 2 + 1):
            b, coins, h = _tail(w, m)
            x = 1025 + 15 * h + 29
            assert x > 1500
            for d, y in rhs:
                count = b[(x - d) // 30] + b[min(h + 1, (x + d) // 30)]
                assert count * 200000000000 >= y << coins
            assert (
                b[(x - 1500) // 30] * 200000000000
                >= (constant + 1304 * 7500**2) << coins
            )
            checks += len(rhs) + 1
    return checks


def _coverage(x):
    assert len(x) == 30 * 1024 * 128
    missing = [min(F(1), F(comb(128 - i, 31), 2**98)) for i in range(129)]
    cells = []
    for k in range(1024):
        odds = [F(1)] * 3
        for row in range(30):
            start = (1024 * row + k) * 128
            block = x[start : start + 128]
            for j in range(3):
                size = sum((v & ((2 << j) - 1)) == (1 << j) for v in block)
                odds[j] *= missing[size]
        cells.append(21 * 224 * max(0, 1 - sum(odds)))
    return cells


def check(x):
    assert 7 * (16**8 - 1) // 15 - (2**32 - 99) < -8 * (16**8 - 1) // 15 + 16**7
    selected = [j for j in range(512) if (j < 80 or j >= 272) and j % 8 < 7]
    assert len(selected) == 280
    energy = _coverage(x)
    total = 0
    for j in selected:
        image = [r * 512 + j for r in range(12) if 3312 <= r * 512 + j < 5712]
        assert len(image) == 5 and all((c - 3312) % 8 != 7 for c in image)
        assert all(not 5712 <= r * 512 + j < 5904 for r in range(12))
        k = 171 * j % 512
        assert (3 * k) % 512 == j and (3 * (k + 512)) % 512 == j
        total += energy[k] + energy[k + 512]
    avg = total / len(selected)
    assert avg > 8850
    passing = 1 - F(47198061, 10**10)
    assert avg - 28672 * (1 - passing) > 8700
    var = 5 * 31 * F(1, 4) * F(3, 4) * F(97, 127)
    assert var * F(comb(128, 31), 2**98) ** 5 < 192
    expected = F(31, 128) * 8700 + passing * F(33, 2) ** 2
    rate = F(-112, 10) - F(3, 100) * 192 + F(2608, 100000) * expected
    assert rate * len(selected) * 128 > 1500000
    print(
        "mean paired low energy before L2 admission >",
        int(avg),
        "on",
        len(selected),
        "columns",
    )
    print("scalar checks", _scalar(), "expected overflows > 3/2")
