from array import array
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb
from random import Random

from affine_profile import _bound
from dense import STARTS, pack
from joint_load import _raw
from joint_masks import _GROUPS
from mask_middle import _T, _energy, _planes
from offset_structure import _rank
from physical import later, word_from_support
from polynomial import Q
from shift_budget import _grid, _prices
from sign_carry import _independent
from sign_energy import _form, _forms
from window_gram import _observe

assert __debug__
_ANCHOR = [t + i for t in STARTS for i in (0, 1)] + list(range(36, 53))
_WORD = word_from_support(_ANCHOR, sum(1 << j for j in range(1, 14, 2)))
_PAIRS = (
    ((76, 74), (76, 10), (64, 78), (64, 14)),
    ((79, 74), (79, 10), (67, 78), (67, 14)),
    ((78, 78), (78, 6), (66, 78), (70, 14)),
    ((77, 78), (77, 6), (65, 78), (69, 14)),
)
_J = {64 * k + i for k in range(8) for i in range(1, 30)}
_MARK = {j for j in _J if j - 1 in _J}
_POS = [t for t in range(1024) if 3 * t % 512 in _J]
_UNITS = (2**128 - 1) // 15
_SINGLES = [*range(16), *range(64, 80)]


def _rot(v, j):
    return (v << j | v >> (128 - j)) % 2**128


def _anchor():
    mask = later(_WORD)
    assert [i for i, e in enumerate(mask) if e] == _ANCHOR
    y = [8 * (sum(mask) - 2 * sum(mask[: i + 1])) for i in range(128)]
    assert [_energy(z) for z in _planes(y)] == [14336, 12371, 64]
    cols = [
        sum((e % 2) << j for j, e in enumerate(pack([int(k == i) for k in range(128)])))
        for i in range(128)
    ]

    def image(x):
        v = 0
        for j in _ANCHOR:
            v ^= _rot(x, j)
        return v & _UNITS

    assert len(_independent(image(c) for c in cols)[0]) == 32
    choices = [(i,) for i in range(128)] + list(combinations(range(128), 2))

    def form(indices):
        v = 0
        for i in indices:
            v ^= cols[i]
        return _form([_rot(v, j) for j in _ANCHOR], _UNITS)

    ids, _ = _independent(form(c) for c in choices)
    assert len(ids) == 30 and choices[ids[0]] == (1,)
    return [pack([int(i in choices[k]) for i in range(128)]) for k in ids]


def _support():
    count = comb(126, 31)
    deficit = 0
    for p, pairs in enumerate(_PAIRS):
        spans = [0]
        for a, b in pairs:
            assert a in _SINGLES and b in _SINGLES and (a + p) % 4 == 0
            v = sum(1 << i for i in range(p, 126, 4) if (i + a - b) % 128 in _ANCHOR)
            added = [v ^ x for x in spans]
            deficit += sum(comb(126 - x.bit_count(), 31) for x in added)
            spans += added
    fail = 29 * F(deficit, 71 * count)
    fail += (
        29 * 4 * F(sum(comb(32, i) * comb(94, 31 - i) for i in range(16, 32)), count)
    )
    assert fail < F(3, 5)
    assert F(count, 2**98) ** 29 > F(1, 64)
    print("support loss upper in millionths", 1 + int(fail * 10**6))


def _positions():
    out = []
    for k, (a, b) in enumerate(_GROUPS):
        cells = [i for i in range(a + 3, b) if i not in _POS]
        n = 1 if k in (0, 8) else 4
        out.extend(cells[:n])
        assert len(cells) - n >= (31 if b - a == 64 else 61)
    free = set(range(1, 1024)) - set(out) - set(_POS)
    assert len(free) == 529 and len([i for i in free if i < 192]) >= 80
    assert len(_POS) == 464 and len(_MARK) == 224 and _POS[15] < 192
    assert all(
        any(16 * t + u + 2 * b not in _POS for b in range(8))
        for t in range(64)
        for u in (0, 1)
    )
    return out, free


def _probability():
    large = F(65, 128) ** 529 * 2**505
    medium = F(17, 32) ** 529 * 2**451
    small = F(3, 4) ** 529 * 2**115
    last = F(17, 32) ** 80 * 2**31 + F(3, 4) ** 80 * 2**3
    assert large + medium + small + last < F(1, 1000)
    assert 9 * 61 * F(1, 2**68) < F(1, 2**58)
    assert (1 - F(3, 5)) * (1 - F(2, 1000)) * F(99, 100) * F(1, 64) > F(1, 256)
    print(
        "binary rank loss upper in millionths",
        int((large + medium + small + last) * 10**6) + 1,
    )


def _images():
    types = Counter(
        (5 - int(80 <= j < 240), j >= 80, 224 * int(80 <= j < 272), j in _MARK)
        for j in range(512)
    )
    risk = F(0)
    for price in (588, 772):
        mean = variance = F(0)
        for (n, small, opening, hit), count in types.items():
            if price == 772 and not hit:
                continue
            _, grid = _grid(n, 0)
            den = 1 << (512 * n)
            table = _prices(small)
            a = b = 0
            for energy, ways in enumerate(grid):
                x = table[price + (opening + energy + 49) // 50]
                a += ways * x
                b += ways * x * x
            mean += count * F(a, den)
            variance += count * (F(b, den) - F(a, den) ** 2)
            if price == 588:
                risk += count * F(sum(grid[600 * 50 - opening + 1 :]), den)
                if hit:
                    risk += count * F(sum(grid[: 320 * 50 - opening]), den)
        assert (mean > _T) == (price == 772)
        risk += variance / (mean - _T) ** 2
        print("grid shift and mean floor", price, int(mean))
    assert risk * F(2**32, Q) ** 38400 < F(1, 100)
    assert (
        511 * max(_prices(s)[604] for s in (False, True))
        + max(_prices(s)[1767] for s in (False, True))
        < _T
    )
    assert max(_T // _prices(s)[1487] for s in (False, True)) == 38
    assert (224 - 38) * 224 == 41664
    assert (9856 + 49) // 50 + (28672 + 49) // 50 == 772
    assert 2 * (14336 + 12371 - 2 * 62 * 2 * 15) == 45974
    profile = Counter(
        (5 - int(80 <= j < 240), j >= 80, 920 * int(j in _MARK)) for j in range(512)
    )
    assert _bound(0, 1, False, 1, profile)[0] >= 512000000000
    print("grid loss upper in millionths", 1 + int(risk * F(2**32, Q) ** 38400 * 10**6))


def _example():
    anchors, free = _positions()
    rng = Random(69)
    x = array("b", [0]) * (30 * 1024 * 128)

    def put(r, t, y):
        k = 128 * (1024 * r + t)
        x[k : k + 128] = array("b", y)

    for t, y in zip(anchors, _anchor(), strict=True):
        put(25, t, y)
    for t in sorted(free):
        for r in range(30 - int(t >= 192)):
            put(r, t, pack([rng.getrandbits(1) for _ in range(128)]))
    order = [29, *range(25), 26, 27, 28]
    d = [u for group in _PAIRS for u in group]
    for i, t in enumerate(_POS):
        r = order[i // 16]
        a, b = d[i % 16]
        base = pack([-8 if j % 4 == 0 or j >= 64 else 0 for j in range(128)])
        assert base == [-8] * 128
        base[b] += 1
        put(25, t, base)
        put(r, t, [int(j == a) for j in range(128)])
    words = [
        (rng.randrange(comb(126, 31)) << 31) + rng.getrandbits(31) for _ in range(30)
    ]
    words[25] = _WORD
    rank = len(_independent(_forms(x, words))[0])
    y = list(_raw(x, words))
    windows = _observe(y)
    ranks = [_rank(windows[a : b - 3]) for a, b in _GROUPS]
    response = [0] * 512
    for t, z in enumerate(y):
        for i, plane in enumerate(_planes(z)):
            response[(3 * t + i) % 512] += _energy(plane)
    low = min(response[j] for j in _MARK)
    print("sample ranks and energy floor", rank, ranks, low)
    assert rank == 929 and low >= 45974
    assert all(
        r > (29 if b - a == 64 else 57)
        for r, (a, b) in zip(ranks, _GROUPS, strict=True)
    )
    assert _rank(windows) == 128


if __name__ == "__main__":
    _support()
    _probability()
    _example()
    _images()
