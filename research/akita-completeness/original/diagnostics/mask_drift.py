from fractions import Fraction as F
from itertools import product
from math import ceil, isqrt
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

import physical
import residual_tape
from band_rows import _response
from joint_drift import _CELL
from joint_load import _digit_energy, _raw
from joint_masks import _GROUPS, _ceiling, _offsets, _rows
from joint_response import _unpack
from mask_credit import _BITS, _cap, _layout, _lower_exp
from shared import _read

assert __debug__

_V = F(21, 80)
_U = F(99, 100)
_LOG = F(461, 100)
_T = F(154, 100)
_OP = 52100 * 10**6


def _limit(s):
    return F(694, 1000) * s + F(11, 10)


def _energy(q):
    return max(0, _U * q / (2 * _V * _OP) - _T * _LOG)


def _ratio(q, s):
    return (_limit(s) - _energy(q) + _LOG) * _V / _U


def _ceilsqrt(v):
    if v <= 0:
        return 0
    return 1 + isqrt(ceil(v) - 1)


def _geometry():
    assert _lower_exp(_LOG) * (1 - _U) > 1
    assert _lower_exp(F(11, 10)) > 3 and _lower_exp(F(694, 1000)) > 2
    assert 128 * 1250 * 10**6 <= 2 * _OP * _T
    assert all(r >= 15 for a, b in _GROUPS for r, _ in _rows(a, b))
    assert 512 * 511 * (F(1, 2**167) + F(54, 2**169)) < F(1, 2**145)
    assert F(1, 2**168) + F(1, 2**180) + F(1, 2**169) < F(1, 2**167)
    sq = F(0)
    n = 0
    for row in range(12):
        start = row * 1024
        planes = [(k // 16) % 3 for k in range(start, start + 1024)]
        count = planes.count(2)
        assert count <= 352
        missing = 0
        for j, d in enumerate(planes):
            if d == 2:
                missing += (j < 32) + 16 * (j < 16)
        bound = 1024 - count - F(17 * count - 2 * missing, 256)
        sq += 14336 * (bound / 1024) ** 2
        n += count
    assert n == 4096
    base = _ceilsqrt(sq)
    assert base == 268
    assert 415**2 > 12 * 14336
    cap = int((_limit(169) + _T * _LOG) * 2 * _V * _OP / _U)
    assert cap == 3467009498484
    print("base", base, "earlier cap", cap)
    return base


def _universal():
    base = _geometry()
    largest = {s: (0, 0) for s in (*_BITS[1:], 169)}
    for j in range(416):
        lo = F(j, 1)
        if lo**2 > 12 * 14336:
            break
        q = F(max(0, j - base) ** 2 * (256 * 1024) ** 2, 352)
        e = min((j + 1) ** 2, 12 * 14336) + 3 * 14336
        for s, pair in largest.items():
            if _energy(q) < _limit(s):
                largest[s] = max(pair, (_ceilsqrt(_ratio(q, s) * e), j))
    assert [v for v, _ in largest.values()] == [993, 1331, 1600, 1829, 1985, 2089]
    print("common RMS", largest)
    return largest


def _family():
    assert sum(x * x for x in _CELL) == 14336
    for a in (5, 6, 7, 8):
        q = F(917504, 8) * (7 * (136 + 256 * a) ** 2 + (119 + 256 * (a - 1)) ** 2)
        p = [
            sum(
                (a if r < 12 and ((r * 1024 + t) // 16) % 3 == 2 else 8)
                - (t % 16 in (4, 5))
                for t in range(1024)
            )
            for r in range(15)
        ]
        e = F(224 * sum(x * x for x in p), 1024**2)
        left = _ratio(q, 169) * e
        assert (_energy(q) > _limit(169)) == (a == 8)
        assert _ceilsqrt(left) == (1724, 1400, 744, 0)[a - 5]
        assert (left > 1250**2) == (a <= 6)
        print("variant", a, int(q), e, _ceilsqrt(left), _energy(q))


def _reduced():
    n = 0
    for u, v, w in product(range(3), repeat=3):
        for z in product(range(2), repeat=4):
            first = (u, v, w, 3)
            second = tuple((i + j) % 4 for i, j in zip(first, z, strict=True))
            p = F(sum(first), 12)
            assert p > 0
            a = [F(i, 3) / p for i in first]
            b = [
                [F(2 * t, x + y) if x + y else F(0) for t in (x, y)]
                for x, y in zip(first, second, strict=True)
            ]
            for cutoff in (2, 3, 4, 5):
                total = sum(
                    max(x, y, x * y) >= cutoff
                    for x, row in zip(a, b, strict=True)
                    for y in row
                )
                assert cutoff * total <= 24
                n += 1
    assert n == 1728
    print("reduced tests", n)


def _replay(work):
    residual_tape._trace(work)
    x = _read(work / "prefix.i8", "b")
    full = _layout()
    for a, b in _GROUPS:
        for r, v in _rows(a, b):
            if v < 60:
                assert any(x[(r * 1024 + a) * 128 : (r * 1024 + b) * 128])
    cells = [_unpack(x[i : i + 128]) for i in range(0, 12 * 1024 * 128, 128)]
    q = sum(
        (1 + (i % 4 != 0))
        * (cells[k][i] + 16 * cells[k + 16][i] + 256 * cells[k + 32][i]) ** 2
        for k in range(len(cells))
        if k // 16 % 3 == 0
        for i in range(128)
    )
    sums = [
        [sum(x[r * 1024 * 128 + i : (r + 1) * 1024 * 128 : 128]) for i in range(128)]
        for r in range(15)
    ]
    e = F(sum(z * z for row in sums for z in row), 1024**2)
    data = _response(work)
    rng = Random(69)
    words = [rng.getrandbits(129) for _ in range(30)]
    raw = list(_raw(x, words))
    data[:3072] = _digit_energy(raw)
    mask = [physical.later(w) for w in words[:15]]
    y = [
        sum(
            (1 if i >= j else -1) * row[(i - j) % 128] * m[j]
            for row, m in zip(sums, mask, strict=True)
            for j in range(128)
        )
        for i in range(128)
    ]
    d = F(sum(a * a for a in y), 1024**2 * 128)
    assert q == 6279316835 and e == F(76778677, 262144) and d == F(2814916351, 33554432)
    assert _ceilsqrt(_ratio(q, 169) * e) == 98
    assert 9**2 < d < 10**2
    assert min(map(min, raw)) >= -2184 and max(map(max, raw)) <= 1911
    assert _energy(q) == 0 and _U * d < _V * e * _LOG
    print("rank zero", q, e, d, _ceilsqrt(_ratio(q, 169) * e))
    z = _offsets(data)
    prices = [_ceiling(z, k, 6660 * 10**6) for k in (28187, _cap(full, 0)[0])]
    assert prices == [191011502232, 155723492232]
    print("prices", prices)


if __name__ == "__main__":
    _universal()
    _family()
    _reduced()
    with TemporaryDirectory() as path:
        _replay(Path(path))
