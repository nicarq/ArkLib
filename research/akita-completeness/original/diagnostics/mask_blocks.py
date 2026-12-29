from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import comb

from mask_moment import _DENSITY, _mass, _parity
from polynomial import Q

assert __debug__


def _diagonals():
    beta = F(81, 80)
    peak = beta ** (4 * 448 * 30)
    z = (_mass(80, 1, 1) * _mass(80, 1, 2) ** 3) ** 120
    assert peak > 2**568 * z
    assert peak**2 > 2 ** (168 + 968) * z**2
    high = beta ** (15 * 14336 * 4 // 16 - 1125)
    assert high * peak**2 > 2 ** (140 + 15 * 129) * z**2
    print("auxiliary coincidence losses above 56, 168 and 140 bits")


def _bound_terms(n):
    def level(s):
        return (_mass(80, s, 1) * _mass(80, s, 2) ** 3) ** (4 * n)

    b = max(_mass(80, 2, w) / _mass(80, 1, w) - 1 for w in (1, 2))
    first = (((1 + b) ** 8 + (1 - b) ** 8) / 2) ** 64
    p = [
        _parity(16, F(325, 1000)),
        _parity(32, F(382, 1000)),
        F(1, 2**98),
        F(1, 2**129),
    ]
    z = level(1)
    assert level(16) > z * 2**568
    assert level(16) == F(81, 80) ** (4 * 448 * n)
    assert F(1, 2**516) * level(16) > z * 2**52
    for j, t in enumerate((2, 4, 8, 16)):
        v = _DENSITY**20 * p[j] ** 5
        assert v * 4**21 < 1
        price = level(t)
        yield (
            v.numerator * price.numerator * z.denominator,
            v.denominator * price.denominator * z.numerator,
        )
    yield first.numerator, first.denominator


def _check_price(n, ceilings):
    parts = list(_bound_terms(n))
    for loss, want in zip((0, 20, 21), ceilings, strict=True):
        scale = 10**9
        lo = sum(
            (scale * top * (1 if i == 4 else 4**loss)) // bottom
            for i, (top, bottom) in enumerate(parts)
        )
        assert (want - 1) * scale < lo * 1000 and (
            lo + len(parts)
        ) * 1000 <= want * scale
        print(
            "joint low singles", n, "missing words", loss, "ratio in thousandths", want
        )


def _source_classes():
    def offset(k):
        return tuple((u - 448) // 128 for u in [k, k + 512])

    classes = {offset(171 * j % 512) for j in range(512)}
    assert len(classes) == 5
    return [
        sorted(set(a + b)) for a, b in combinations_with_replacement(sorted(classes), 2)
    ]


def _early(slots, offsets):
    products = {8 * (r - 15) + a for r in range(16, 21) for a in offsets}
    assert 4 <= min(products) and max(products) <= 44
    support = {t: {6 * s % 256 for s in slots if 6 * s // 256 == t} for t in products}
    assert all(all((j + 256 * t) % 6 == 0 for j in js) for t, js in support.items())
    slack = []
    for i in range(3):
        rows = sorted(len(support[t]) for t in products if t % 3 == i)
        slack.extend(n - k for k, n in enumerate(rows))
    assert min(slack) >= 4
    return len(products), min(slack)


def _late(native, offsets):
    products = {8 * (r - 15) + a for r in range(24, 29) for a in offsets}
    assert 68 <= min(products) and max(products) <= 108
    observed = set()
    complete = []
    for t in products:
        start = 256 * t - 16768
        observed.update(range(start // 11, (start + 255) // 11 + 1))
        complete.append((start + 256) // 11 - (start + 10) // 11)
    fixed = sum(native[g] < 256 for g in observed)
    assert min(complete) >= 22 and fixed <= 130 and len(products) <= 20
    assert Q > 2**31
    bits = 2048 * (31 * min(complete) - 3 * (fixed + len(products) - 1))
    assert bits > 400000
    return fixed, min(complete), bits


def _layout():
    slots = [i if i < 640 else 640 + 5 * (i - 640) for i in range(1024)]
    native = {315 * i % 1024: s for i, s in enumerate(slots)}
    assert len(native) == len(set(slots)) == 1024 and max(slots) < 2560
    assert set(range(640)).issubset(slots)
    assert comb(64, 31) * comb(33, 10) > 2**87
    shapes = _source_classes()
    early = [_early(slots, s) for s in shapes]
    late = [_late(native, s) for s in shapes]
    assert len(shapes) == 15 and max(n for n, _ in early) == 20
    assert 15 * 20 * 2 * (F(1, 2**512) + F(1, 2**400000)) < F(1, 2**502)
    print(
        "source classes",
        len(shapes),
        "early minimum surplus",
        min(k for _, k in early),
        "late fixed slots",
        max(t for t, _, _ in late),
        "late minimum bits",
        min(b for _, _, b in late),
    )


if __name__ == "__main__":
    _layout()
    _diagonals()
    _check_price(30, [5296, 5842, 7479])
    _check_price(32, [5296, 8794, 19287])
