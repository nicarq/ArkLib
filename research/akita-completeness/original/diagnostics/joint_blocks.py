from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb

import affine_profile
import band_rows
from polynomial import Q
from shift_budget import BAND, _prices

assert __debug__
_LIMIT = 39 * BAND // 40
_PEAK = 2 * 14336
_SLOPE = 34952
_BLOCKS = 14
_BASE = 24000
_UPPER = 1950


def _layout():
    active = []
    for i in range(5, 12):
        for t in (i, i + 24):
            row, pos = divmod(15808 + 128 * t, 1024)
            assert row == (16 if t == i else 19) and pos == 64 + 128 * (i - 5)
        active.extend(range(pos, pos + 128))
    assert active == list(range(64, 960))
    for s in range(0, 896, 64):
        for t in range(s, s + 64):
            assert t // 128 == (t ^ 32) // 128
            assert t // 64 == (t ^ 32) // 64
            assert (t ^ 32) % 16 == t % 16
    labels = [set() for _ in range(512)]
    for t in active:
        for p in range(3):
            labels[(3 * t + p) % 512].add((t - 64) // 64)
    seen = max(len(a | b) for a in labels for b in labels)
    assert seen == 11
    for mask in range(1 << _BLOCKS):
        for i in range(_BLOCKS):
            other = mask ^ (1 << i)
            assert (other.bit_count() - mask.bit_count()) ** 2 == 1
    assert 31 * (8 + 16 + 16) <= 1911
    print("bits touched by any two columns", seen, "of", _BLOCKS)


def _score(x):
    return ((x + 8) % 16 - 8) ** 2 + ((x + 8) // 16) ** 2


def _walk(n, k, cap):
    width = 132
    assert n <= 126 and k <= 31 and cap >= 0
    assert sum(comb(n, i) * 2**i for i in range(k + 1)) < 2**width
    keep = 2 ** (width * (cap + 1)) - 1
    states = {(0, 1): 1}
    for i in range(n):
        update = Counter()
        for (t, x), mass in states.items():
            for sign in (-1, 0, 1):
                j = t + abs(sign)
                y = x - sign
                if j <= k <= j + n - i - 1 and abs(y) <= k - j:
                    e = (1 if i % 4 == 0 else 2) * _score(y)
                    update[j, y] += (mass << (width * e)) & keep
        states = update
    count = states[k, 0]
    return [(count >> (width * i)) % (2**width) for i in range(cap + 1)]


def _small():
    law = Counter()
    for signs in product((-1, 0, 1), repeat=8):
        if sum(signs) != 1 or sum(map(abs, signs)) != 5:
            continue
        x, energy = 1, 0
        for i, s in enumerate(signs):
            x -= s
            energy += (1 if i % 4 == 0 else 2) * _score(x)
        law[energy] += 1
    assert _walk(8, 5, 200) == [law[t] for t in range(201)]
    assert max(law) <= 200


def _lower():
    assert comb(126, 31) < 2**98
    counts = _walk(126, 31, _UPPER // 2)
    count = sum(counts[890:])
    assert count == 3767180783284001493376249463279822775
    assert count * 2**8 > 2**129
    floor = _PEAK + 2 * 890
    cost, complete, lower, upper = band_rows._bounds(
        "all hits", [_BASE // 50] * 512, [floor] * 512
    )
    assert cost == 501450838336 > _LIMIT
    assert complete == 512 * 511 and lower == upper == 252416
    h = (floor + 49) // 50
    assert affine_profile._bound(
        0, 1, False, 1, {(5, False, h): 80, (4, True, h): 160, (5, True, h): 272}
    ) == (533375108640, 80)
    assert 533375108640 > BAND
    atom = F(count, 2 ** (129 + 129 + _BLOCKS - 1))
    assert atom < F(1, 2**149)
    assert atom * lower > F(1, 2**132)
    print("walk count", count, "single event below 2^-149, counted above 2^-132")


def _chord():
    total = 0
    for small, n in ((False, 80), (True, 432)):
        v = _prices(small)

        def price(x, v=v):
            return v[(_BASE + _UPPER + x + 49) // 50]

        top = price(_PEAK)
        total += n * top
        for x in range(_PEAK + 1):
            assert price(x) <= top - _SLOPE * (_PEAK - 22 - x)
    assert total == 514676253616
    deficit = (total - _LIMIT - 1) // _SLOPE + 22 * 512
    assert deficit == 454049
    assert 64 * 14336 - deficit > 64 * 7241
    print("total deficit at most", deficit)


def _grid(h, threshold):
    def mass(w):
        return max(
            sum(
                (h + 1) ** (w * x * x) * h ** (w * (64 - x * x))
                for x in range(p - 8, 8, 2)
            )
            for p in (0, 1)
        )

    num = mass(1) ** 32 * mass(2) ** 96
    den = 8**128 * h ** (14336 - threshold) * (h + 1) ** threshold
    return num, den


def _upper():
    num, den = _grid(88, 7241)
    assert 2**635 * num**32 < den**32
    assert (2**32) ** 512 < 2 * Q**512
    assert 512 * 511 * 2 * 2 * 2**615 <= 2**635
    print("swapped block, count below 2^-615")


if __name__ == "__main__":
    _layout()
    _small()
    _lower()
    _chord()
    _upper()
