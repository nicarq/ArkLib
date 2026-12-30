from fractions import Fraction as F
from functools import cache
from itertools import product
from math import ceil, comb, factorial, isqrt
from pathlib import Path
from runpy import run_path

from joint_load import _MU, _wide
from joint_masks import _GROUPS, _MOMENTS, _SCALE, _rows
from polynomial import Q

assert __debug__

_UNIVERSAL = Path(__file__).resolve().parents[1] / "universal"
_SHELL = run_path(str(_UNIVERSAL / "valuation.py"))
_BITS = (0, 32, 64, 96, 128, 152)
_DEN = 100000
_DENSITY = F(1001, 1000)


@cache
def _collision(layer):
    bounds = _SHELL["bound"](layer, 128)
    bounds[2] = F(1, 2 ** (98 + 31 * layer))
    out = [0]
    for k in range(2, 11, 2):
        v = bounds[k]
        out.append(max(out[-1], (v.denominator // v.numerator).bit_length() - 1))
    return tuple(out)


def _powers(early, late):
    return early, late // 2, late - late // 2


def _saving(early, late, layer):
    costs = _collision(layer)
    return sum(costs[k // 2] + costs[(k + 1) // 2] for k in _powers(early, late)) // 2


@cache
def _terms(n, k):
    def shifted(m):
        return sum(comb(k, i) * m[i] * (-n * _MU) ** (k - i) for i in range(k + 1))

    f = shifted(_MOMENTS["law"](n, 2))
    c = shifted(_wide(n))
    t = (n * (_SCALE**2 - _MU)) ** k
    assert 0 <= f <= c <= t
    return f, c, t


@cache
def _limit(n, early, late, bits):
    a, b = (_saving(early, late, layer) for layer in range(2))
    assert 0 <= a <= b
    best = (_DEN, 0)
    for k in range(2, 97, 2):
        f, c, t = _terms(n, k)
        lhs = 1001 * ((f << b) + (c << (b - a)) + t) * _DEN**k << 169

        def valid(v, lhs=lhs, k=k):
            gap = n * (_SCALE**2 * v - _DEN * _MU)
            return gap > 0 and lhs < 1000 * gap**k << (b + bits)

        if not valid(best[0] - 1):
            continue
        lo, hi = 0, best[0] - 1
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if valid(mid):
                hi = mid
            else:
                lo = mid
        assert valid(hi) and not valid(hi - 1)
        best = hi, k
    return best


def _cap(profile, bits):
    assert len(profile) == len(_GROUPS)
    total = sum(
        (b - a) * _limit(b - a, e, l, bits)[0]
        for (a, b), (e, l) in zip(_GROUPS, profile, strict=True)
    )
    cap = (1000 * total + _DEN - 1) // _DEN
    square = F((2 * _SCALE) ** 2 * cap, 1024000)
    rms = isqrt((square.numerator - 1) // square.denominator) + 1
    assert (rms - 1) ** 2 < square <= rms**2
    return cap, rms


def _layout():
    full = []
    count = 0
    for a, b in _GROUPS:
        rows = tuple(_rows(a, b))
        early = [v for _, v in rows if v < 65]
        late = [v for _, v in rows if v >= 65]
        assert len({r for r, _ in rows}) == len(rows)
        assert len(late) == len({v % 11 for v in late})
        assert len(early) <= 9 and len(late) <= 6
        count += len(early) * len(late)
        full.append((sum(v < 60 for v in early), len(late)))
    assert count <= 9 * 9 * 6
    errors = 256 * F(1, 2**187) + 6 * F(1, 2**5300) + 642 * F(1, 2**255)
    pairs = count * (2 * errors + 4 * F(1, 2**16382))
    pairs += 2 * 65 * 44 * F(1, 2**40959)
    assert pairs < F(1, 2**168)
    assert F(2**32, Q) ** 6144 < _DENSITY
    charge = F(1, 2**168) + F(1, 2**180) + F(9 * len(_BITS), 2**169)
    assert 512 * 511 * charge < F(1, 2**145)
    return tuple(full)


def _lower_exp(x):
    return sum(F(x) ** i / factorial(i) for i in range(32))


def _high(bits):
    k = ceil(F(694, 1000) * bits)
    assert _lower_exp(F(694, 1000)) > 2
    caps = []
    for u, log in ((F(94, 100), 3), (F(98, 100), 4), (F(99, 100), 5)):
        assert _lower_exp(log) * (1 - u) > 1
        energy = F(21, 40) * 52100 * 10**6 * (k + F(154, 100) * log) / u
        for b in range(42000, 65001, 500):
            h = max([0] + [b * i**2 - (256 * i - 136) ** 2 for i in range(1, 9)])
            caps.append(ceil((917504 * h + energy) / b))
    return min(caps)


def _compare():
    full = _layout()
    hs = [_high(b) for b in _BITS[1:]]
    assert hs == [16074945, 26787459, 37090811, 47269751, 55053141]
    assert _collision(0) == (0, 98, 114, 120, 121, 121)
    assert _collision(1) == (0, 129, 174, 202, 219, 229)
    print("H thresholds", hs)
    print("collision exponents", _collision(0), _collision(1))
    for e, l in product(range(10), range(7)):
        for n in (64, 128):
            row = [_limit(n, e, l, b)[0] for b in _BITS]
            assert sorted(row, reverse=True) == row
            for i, v in zip(_BITS, row, strict=True):
                if e:
                    assert v <= _limit(n, e - 1, l, i)[0]
                if l:
                    assert v <= _limit(n, e, l - 1, i)[0]
    for pair in ((0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (2, 4), (2, 5), (7, 5)):
        print(pair, [_cap((pair,) * 9, b)[1] for b in _BITS])
    caps = [_cap(full, b) for b in _BITS]
    assert [x for x, _ in caps] == [17590, 12342, 8843, 6508, 4913, 3693]
    print("full", caps)
    print("late only", [_cap([(0, l) for _, l in full], b) for b in _BITS])


if __name__ == "__main__":
    _compare()
