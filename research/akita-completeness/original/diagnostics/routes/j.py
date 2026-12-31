from fractions import Fraction
from math import ceil, comb
from pathlib import Path

assert __debug__

_Q = 2**32 - 99
_PIVOTS = [j for j in range(48) if j % 16 < 14][:31]
_COLUMNS = [j for j in range(48, 1024) if j % 16 < 14]


def _cell(odd, flip):
    x = [0] * 128
    for k in range(0, 128, 4):
        x[k] = -8 * odd
    for n in range(48):
        k, j = 4 * (n % 16), 1 + n // 16
        x[k + j] = -8 * (odd != (n == flip))
        x[k + 64 + 4 - j] = -8 * (n == flip)
    y = []
    for i in range(128):
        k, j = 4 * (i % 16), i // 16 % 4
        if not j:
            y.append(x[k + i // 64 * 64])
        elif i < 64:
            y.append(x[k + j] + x[k + 64 + 4 - j])
        else:
            y.append(x[k + 64 + j] - x[k + 4 - j])
    return y


def _layout():
    assert len(_PIVOTS) == 31 and len(_COLUMNS) == 854
    assert 256 * 2048 * 3 // 128 == 12 * 1024
    image_start = 12 * 1024 + 110 * 512 * 8 // 128
    suffix = image_start + 110 * 2048 * 8 // 128
    assert image_start % 16 == 0 and suffix == 29 * 1024 + 192
    assert max(_PIVOTS) < 192
    assert -8 * sum(16**i for i in range(3)) == -2184
    assert -8 * sum(16**i for i in range(7)) > 7 * sum(16**i for i in range(8)) - _Q
    for odd in (False, True):
        base = _cell(odd, None)
        assert set(map(abs, base)) == {8 * odd}
        free = set()
        for n in range(48):
            change = [b - a for a, b in zip(base, _cell(odd, n), strict=True)]
            assert change.count(-16) == 1 and change.count(0) == 127
            free.add(change.index(-16))
        start = 80 if odd else 16
        assert free == set(range(start, start + 48))
    assert (11 * 31 * 8) % 16 == 8
    assert sorted((3 * i + 1) % 512 for i in range(1024)) == sorted([*range(512)] * 2)


def _middle():
    support = sum(Fraction(comb(48, i) * comb(80, 31 - i), 4**i) for i in range(32))
    assert 128 * 4**139 * (support / 2**98)**29 < Fraction(1, 2**168)
    r = Fraction(29, 30)
    values = [r ** ((i - 8) ** 2) for i in range(16)]
    for u in range(16):
        moment = sum(comb(139, i) * values[(u + i) % 16] for i in range(140)) / 2**139
        assert moment < Fraction(607, 1000)
    cutoff = ceil(Fraction(4100 * 512, 224))
    assert Fraction(607, 1000)**len(_COLUMNS) / r**cutoff < Fraction(1, 2**155)


def _images():
    r = Fraction(1199, 1200)
    single, double = [sum(r**(w * i * i) for i in range(-8, 8)) / 16 for w in (1, 2)]
    product = Fraction(2**32, _Q)**128 * (single**32 * double**96)**8
    assert product < Fraction(7, 10) * r**ceil(Fraction(22000 * 512, 300))
    assert Fraction(7, 10)**300 < Fraction(1, 2**154)


def _prices():
    for rows in (11, 12):
        path = Path(__file__).resolve().parents[2] / f"l3/direct{rows}.txt"
        table = [tuple(map(int, s.split())) for s in path.read_text().splitlines()]
        assert table[-1][1] == 512 * 10**9
        table.append((12 * 14336, 512 * 10**9))
        for index, (e, price) in enumerate(table):
            assert index == len(table) - 1 or e == 50 * index
            assert price >= 977000000 + 170000 * (e - 54500)
    total = 2 * 224 * 64 + 4100 + 22000
    assert 977000000 + 170000 * (total - 54500) == 1023240000
    fail = Fraction(47198061, 10**10)
    bad = sum(Fraction(1, 2**n) for n in (168, 155, 154))
    assert bad / (1 - fail) + fail**4096 < Fraction(1, 2**153)
    print(len(_COLUMNS), total, "price >= 1.02324 except on mean mass < 2^-153")


if __name__ == "__main__":
    _layout()
    _middle()
    _images()
    _prices()
