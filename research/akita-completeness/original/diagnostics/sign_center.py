from fractions import Fraction as F
from functools import cache
from math import ceil, comb, factorial
from pathlib import Path
from runpy import run_path

from joint_masks import _GROUPS, _LIMIT, _PARTIAL, _rows
from polynomial import Q
from shift_budget import _prices

assert __debug__

_MEAN = 23196
_CHARGE = 8400
_CEILING = 17920


def _atoms(u, taps):
    k = taps - u
    for a in range(u + 1):
        for b in range(k + 1):
            multiplicity = comb(u, a) * comb(k, b) * 2**b
            first = 924**a * 383 ** (u - a) * 708**b * 1000 ** (k - b)
            second = 708**u * 1000**k if b == 0 else 0
            yield multiplicity, 32 * first + 8 * second
    yield (2**k - 1) * 2**u, 8 * 708**u * 1000**k


def _moment(u, rate, taps=31):
    den = 1000**taps * rate.denominator
    count = 2 ** (2 * taps - u)
    total = count * den
    used = 0
    for n, value in _atoms(u, taps):
        q, r = divmod(value * rate.numerator, den)
        total += n * (((den + r) << q) - den)
        used += n
    assert used <= count
    return F(total, count * den)


def _fourier():
    assert 2 * 708**2 > 1000**2
    assert 2 * 924**2 - 1000**2 > 0 and (2 * 924**2 - 1000**2) ** 2 * 2 > 1000**4
    assert (1000**2 - 2 * 383**2) ** 2 * 2 < 1000**4
    f = [((j + 8) % 16 - 8) ** 2 for j in range(16)]
    assert all(
        f[(j + 1) % 16] + f[j - 1] - 2 * f[j] == 2 - 32 * (j == 8) for j in range(16)
    )
    assert [F(sum(f[8::k] + f[:8][::k]), 16 // k) for k in (1, 2, 4, 8)] == [
        F(43, 2),
        22,
        24,
        32,
    ]
    assert F(2**32, Q) ** 2048 < F(1001, 1000)
    for rate in (F(5, 4), F(11, 8), F(7, 5), F(3, 2)):
        m, u = max((_moment(i, rate), i) for i in range(32))
        num = ceil(m * 10**7)
        bounds = []
        for n in (8, 128):
            lhs = 1001**62 * num ** (224 * n) << (62 * 181)
            rhs = 1000**62 * (10**7) ** (224 * n)
            exp = lhs.bit_length() - rhs.bit_length()
            exp += (rhs << exp) <= lhs
            assert rhs << (exp - 1) <= lhs < rhs << exp
            bounds.append(ceil(exp / rate))
        print(
            "rate, worst parity count, M upper, cutoffs", rate, u, F(num, 10**7), bounds
        )
        if rate == F(11, 8):
            assert num <= 10081000 and max(bounds) <= _CHARGE


def _costs():
    run_path(str(Path(__file__).resolve().parents[1] / "universal/universalmean.py"))
    assert all(
        42325 * ((y + 136) // 256) ** 2 <= y * y + 27925 for y in range(-14880, 14881)
    )
    assert 2 * 930 * 14336 + 224 * 27925 <= 778 * 42325
    assert 224 * 243 <= 5444 * 10 and 2 * (224 * 24 + 5444 + 778) == _MEAN
    assert 2 * 224 * (64 - 24) == _CEILING
    assert _LIMIT == 499200000000
    assert {v for a, b in _GROUPS for _, v in _rows(a, b)} == set(range(109))
    grids = 109 + 15 * len(_PARTIAL)
    assert grids == 229 and F(grids, 2**181) + F(1, 2**320) < F(1, 2**173)
    assert sum(F(129**i, factorial(i)) for i in range(200)) > 2**186
    assert (F(1, 2**173) + F(512 * 8, 2**186)) * 512 * 511 < F(47, 1000 * 2**150)


def _price(small, g, r):
    v = _prices(small)
    return v[min(len(v) - 1, g + ceil(F(r, 50)))]


@cache
def _slope(small, g, start):
    base = _price(small, g, start)
    return max(
        (
            F(_price(small, g, start + t) - base, t)
            for t in range(1 + (-start) % 50, _CEILING + 1, 50)
        ),
        default=F(),
    )


def _envelope(g, extra, total):
    assert len(g) == len(extra) == 512
    base = slope = 0
    for j, (z, t) in enumerate(zip(g, extra, strict=True)):
        start = _MEAN + t
        base += _price(j >= 80, z, start)
        if total:
            slope = max(slope, _slope(j >= 80, z, start))
    return ceil(base + slope * total)


def _margin(g, total):
    def fits(t):
        return _envelope(g, [t] * 512, total) <= _LIMIT

    if not fits(0):
        return None
    lo, hi = 0, 16000
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if fits(mid):
            lo = mid
        else:
            hi = mid
    assert fits(lo) and not fits(hi)
    return lo


if __name__ == "__main__":
    _fourier()
    _costs()
    for z in (450, 480, 500, 520, 540, 550, 560):
        g = [z] * 512
        print(
            "constant offset, plug-in, one feasible increment",
            z,
            _envelope(g, [0] * 512, 9 * _CHARGE),
            _margin(g, 9 * _CHARGE),
        )
