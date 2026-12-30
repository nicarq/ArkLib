from collections import Counter
from itertools import product
from math import comb

from shift_budget import _prices

assert __debug__

_T = 499200000000


def _small():
    for n in range(2, 10):
        words = list(product(range(2), repeat=n))
        left = [w for w in words if sum(w) % 2 == n % 2]
        right = [w for w in words if sum(w) % 2 != n % 2]
        assert sum(all(w) for w in left) == 1 and not any(all(w) for w in right)
        for j in range(n):
            p = Counter(w[:j] + w[j+1:] for w in left)
            q = Counter(w[:j] + w[j+1:] for w in right)
            assert p == q and max(p.values()) == 1


def _letters():
    weights = [1, 2, 2, 2] * 32
    low = [2 if i == 1 else 6 for i in range(128)]
    high = [2 * int(i == 0 or (i % 4 != 0 and i < 83)) for i in range(128)]
    for sign, u, v, w in product((-1, 1), (0, 1), (0, 1), (0, 1)):
        y = [
            sign * ((u + 16 * v) * a + 256 * w * b)
            for a, b in zip(low, high, strict=True)
        ]
        digits = [
            ((x + 8) % 16 - 8, (x + 136) // 16 % 16 - 8, (x + 136) // 256)
            for x in y
        ]
        assert all(x % 2 == 0 and abs(x) <= 614 for x in y)
        energy = [sum(w * x**2 for w, x in zip(weights, plane, strict=True))
                  for plane in zip(*digits, strict=True)]
        assert energy == [8000 * u, 8000 * v, 500 * w]
    assert 2 * (8000 + 8000 + 500) == 33000 and 2 * 33000 >= 58302


def _atoms():
    wrapped = 0
    for a in product((1, 8, 15, 16), repeat=5):
        for b in (1, 8, 15, 16):
            coeff = a + (b,) * 4
            wrapped += sum(coeff) >= 128
            counts = Counter({0: 1})
            for x in coeff:
                counts += Counter({(r + x) % 128: n for r, n in counts.items()})
            assert sum(counts.values()) == 512 and max(counts.values()) <= 126
    print("vectors reaching residue wrap", wrapped)
    assert wrapped == 259
    assert comb(9, 4) == 126 < 512 // 4
    assert all((y + 136) // 256 == 0 for y in range(-128, 129) if y % 256 == 0)


def _variant():
    weights = [1, 2, 2, 2] * 32
    for u, v, w in product((0, 1), repeat=3):
        energy = [0, 0, 0]
        for i, weight in enumerate(weights):
            a = 6 if u != (i == 1) else 2
            b = 6 if v != (i == 1) else 2
            c = 2 * w * int(i == 0 or (i % 4 != 0 and i < 83))
            for sa, sb, sc in product((-1, 1), repeat=3):
                y = sa * a + 16 * sb * b + 256 * sc * c
                assert ((y + 8) % 16 - 8, (y + 136) // 16 % 16 - 8,
                        (y + 136) // 256) == (sa * a, sb * b, sc * c)
                assert abs(y) <= 102 or abs(y) >= 410
            energy[0] += weight * a**2
            energy[1] += weight * b**2
            energy[2] += weight * c**2
        assert energy == [960 + 7040 * u, 960 + 7040 * v, 500 * w]
    assert (8000 + 960) // 2 < 4928
    assert 410 - 102 > 2 * 16


def _bridges():
    for a in product((0, 4, 9, 16), repeat=5):
        ys = [abs(sum(x * s for x, s in zip(a, signs, strict=True)))
              for signs in product((-1, 1), repeat=5)]
        for lo, hi in ((0, 33), (3, 37), (8, 48)):
            below = sum(y <= lo for y in ys)
            above = sum(y >= hi for y in ys)
            mid = len(ys) - below - above
            assert (hi - lo)**2 * below * above <= 2 * sum(x*x for x in a) * mid * len(ys)


def _check():
    _variant()
    _bridges()
    _atoms()
    _small()
    _letters()
    sizes = [len(range(i, 512, 156)) for i in range(156)]
    assert min(sizes) == 3 and sum(sizes) == 512
    v = [_prices(flag) for flag in (False, True)]

    def total(x):
        return 80 * v[0][430 + x] + 432 * v[1][430 + x]

    drop = min(a[1090] - a[430] for a in v)
    assert total(660) == 501450838336 > _T >= total(660) - 3 * drop == 498520059292
    assert total(660) - 3 * min(a[1090] - a[507] for a in v) == 498523267645 < _T
    assert total(583) == 244916049120
    for x in range(1168):
        y = min(x, 1167 - x)
        assert total(y) + max(a[430+x] - a[430+y] for a in v) <= _T
    saving = max(a[1597] - a[430] for a in v)
    assert total(1167) - 486 * saving > _T
    assert 487 * 512 == 7792 * 2**5 and 7792 > 4056
    assert 155 < 2 * 129 and 930 - 156 == 774
    for n, r in ((774, 240), (854, 212)):
        assert comb(n, 2) >= 8
        for k in (384, 386):
            assert r <= k <= n - r and comb(n, k) >= 2**(756 if n == 774 else 680)
    assert 774 > 240 and 854 > 211 and 774 + 855 > 578
    print("155-column laws match, projected charge units at least 7792 versus zero")


if __name__ == "__main__":
    _check()
