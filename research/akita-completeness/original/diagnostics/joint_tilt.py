from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, factorial, prod
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

import numpy as np

from band_rows import _bounds, _response
from joint_gate import _layout
from joint_load import _raw
from movement_low import _pair_depths, _rank
from physical import later
from residual_tape import _trace
from shift_budget import _prices
from sign_score import _costs, _energies
from shared import _read

assert __debug__
_WEIGHTS = np.tile([1, 2, 2, 2], 128)
_SCALES = (196000, 205000, 220000, 240000, 260000, 300000, 350000,
           400000, 500000, 600000, 800000, 1000000, 1150000, 1400000)
_PENALTIES = (1, 128, 200, 240, 256, 4096, 32768, 40000, 46000, 47000,
              48000, 50000, 60000, 65536, 70000, 75000, 80000, 85000,
              90000, 95000, 100000, 120000, 150000, 180000, 220000, 300000, 10**9)


def _det_lower(gram, weights, scale):
    assert np.all(scale % weights == 0) and 0 < scale <= 2**31
    multiplier = 2**31 // scale
    diagonal = scale // weights
    assert np.max(np.abs(gram)) <= 2**30 and gram.dtype == np.int64
    a = (np.diag(diagonal) - gram) * multiplier
    denominator = prod(int(v) for v in diagonal * multiplier)
    numerator = 1
    while len(a):
        pivot = int(a[0, 0])
        if pivot <= 0:
            return None
        numerator *= pivot
        v = a[0, 1:]
        assert np.max(np.abs(a)) <= 2**31
        a = a[1:, 1:] - np.outer(v, v)//pivot
        a.flat[::len(a)+1] -= len(a)
    assert 0 < numerator <= denominator
    return numerator, denominator


def _ceil_log(n, d):
    b = n.bit_length() - d.bit_length()
    return b + ((n << max(0, -b)) > (d << max(0, b)))


def _raw_bound(r, d, table):
    out = []
    for scale, (num, den) in table.items():
        bits = 372 - 2*r + _ceil_log(comb(r, d)**2 * den, num)
        out.append(((scale * bits * 694)//1000, scale))
    return min(out)


@cache
def _envelopes(a):
    def f(y):
        l = (y+8) % 16 - 8
        m = (y+136)//16 % 16 - 8
        h = (y+136)//256
        assert y == l + 16*m + 256*h
        return a*(l*l + m*m + h*h) - y*y
    return tuple(max(f(y) for y in range(-2184+j, 1912, 4)) for j in range(4))


def _total(r, d, q, w0):
    values = []
    for a in _PENALTIES:
        z = _envelopes(a)
        total = (w0-2*r)*max(z[0], z[2]) + (896-w0)*max(z[1], z[3])
        total += 2*(r-d)*z[0] + 2*d*z[2]
        values.append(((total + q)//a, a))
    return min(values)


def _check_small():
    real_cap = Fraction(694, 1000)*373*Fraction(1, 500)
    assert int(real_cap) < Fraction(1, 1000) < real_cap
    assert sum(Fraction(694, 1000)**n / factorial(n) for n in range(7)) > 2
    for a, b, c in product(range(1, 6), range(-2, 3), range(1, 6)):
        if a*c < b*b:
            continue
        result = _det_lower(np.array([[a, b], [b, c]]), np.array([1, 2]), 10)
        det = (10-a)*(5-c)-b*b
        if det <= 0:
            assert result is None
        else:
            p, q = result
            assert 0 <= det*q - 50*p < q//100000
    for n in range(1, 80):
        for d in range(1, 80):
            b = _ceil_log(n, d)
            assert 2*Fraction(n, d) > Fraction(2)**b >= Fraction(n, d)
    for z in product(range(2), repeat=2):
        laws = []
        for signs in product(range(2), repeat=10):
            x = [signs[2*i:2*i+2] for i in range(5)]
            a = sum(p ^ (q if i % 2 else 0) for i, (p, q) in enumerate(x)) % 2
            b = sum(q for _, q in x) % 2
            if (a, b) == z:
                laws.append([1-2*s for s in signs])
        assert len(laws) == 256
        for direction in ((1,)*10, tuple(range(-4, 6)), (3, -2)*5):
            values = [sum(u*v for u, v in zip(row, direction)) for row in laws]
            assert sum(values) == 0
            assert sum(v*v for v in values) == len(laws)*sum(k*k for k in direction)


def _price(x, words, dense):
    _, taps = _pair_depths(x, words)
    matrix = taps[::-1].astype(np.int64)
    even = matrix.sum(axis=0) % 2 == 0
    sites = np.flatnonzero(even & (_WEIGHTS == 2))

    def ranks(n):
        return [_rank(matrix[i::5, sites[:n]]) for i in range(5)]

    r = 0 if dense else 183
    assert ranks(r) == [r]*5
    if dense:
        assert _rank(matrix[:, even]) == 65
    else:
        assert ranks(184) == [184, 184, 184, 184, 183]
        assert ranks(186) == [186, 185, 186, 185, 185]
    gram = matrix.T @ matrix
    scales = _SCALES[-3:] if dense else _SCALES[:-2]
    table = {s: _det_lower(gram, _WEIGHTS, s) for s in scales}
    assert all(table.values())
    w0 = int(_WEIGHTS[even].sum())
    assert w0 == (741 if dense else 450)
    single, scale = _raw_bound(0, 0, table)
    print("unconditional", single, scale, _total(0, 0, single, w0))
    assert single == (262332000 if dense else 82838616)
    assert _total(0, 0, single, w0)[0] == (118657 if dense else 110621)
    expected = {
        0: (28315200, 109276), 4: (39308160, 109327), 45: (72092720, 107849),
        91: (81750424, 105496), 183: (28315200, 99024),
    }
    bounds = []
    for d in range(r+1):
        raw, scale = _raw_bound(r, d, table)
        joint, penalty = _total(r, d, raw, w0)
        bounds.append(joint)
        if not dense and d in expected:
            assert (raw, joint) == expected[d]
        if d in (0, 1, 4, 8, 12, 20, 45, 91, 183):
            print("bucket", d, raw, scale, joint, penalty)
    print("maximum", max(bounds), bounds.index(max(bounds)))
    assert bounds.index(max(bounds)) == (0 if dense else 2)
    return max(bounds)


def _lift_mass(hist):
    steps = np.arange(1, 257, dtype=np.int32)
    magnitudes = np.arange(17, dtype=np.int32)
    residues = (magnitudes[:, None]*steps+256) % 512 - 256
    lower = (hist @ (residues**2)).min(axis=0)
    assert tuple(lower[2:5]) == (191520, 340480, 532000)
    assert lower[5:].min() == 766080
    for h, n in ((2, 1), (3, 3), (4, 5), (5, 9), (6, 12)):
        assert 9*int(lower[h-1:].min()) > n*2*512**2
    assert 1 - Fraction(10*32586, 2*512**2) > Fraction(3, 8)
    assert 1 - Fraction(10*136**2, 2*512**2) > Fraction(5, 8)
    assert 888**2 > 2*32586*12
    assert sum(Fraction(3**i, factorial(i)) for i in range(9)) > 20
    loss = Fraction(2, 10) + Fraction(2, 20) + Fraction(2, 100)
    loss += Fraction(2, 20**3) + Fraction(502, 20**4)
    assert (1 + 2*Fraction(3, 8)*Fraction(5, 8) - loss)/512 - Fraction(2, 20**4) > Fraction(1, 512)


def _projection(grid, words):
    def shifts():
        for row, word in enumerate(words):
            for k, sign in enumerate(later(word)):
                if sign:
                    c = np.roll(grid[row], k, axis=1)
                    c[:, :k] *= -1
                    yield c
    totals = [int(c.sum()) for c in shifts()]
    row_sums = np.zeros((1024, 128), dtype=np.int64)
    for c, t in zip(shifts(), totals, strict=True):
        row_sums += c.astype(np.int64)*t
    selected = row_sums <= 8000000
    size = int(selected.sum())
    coeff = [int(c[selected].sum()) for c in shifts()]
    var = sum(v*v for v in coeff)
    assert (size, sum(map(abs, coeff)), var) == (43875, 2677294, 10908773206)
    assert sum(map(abs, coeff)) < 120*size
    assert sum(map(abs, totals)) == 32709718 > 136*131072
    assert 1000*(136*131072)**2 < 2*186*693*sum(v*v for v in totals)
    cuts = []
    for d in (0, 1, 4, 45, 91, 183):
        b = 187 - 183 + (comb(183, d)-1).bit_length()
        cuts.append(next(t for t in range(200) if 1000*(t*size)**2 >= 2*694*b*var))
    assert cuts == [6, 10, 16, 35, 38, 6]
    print("joint projection", size, var, cuts)


def _joint_obstruction(x, words, work):
    grid = np.asarray(x, dtype=np.int32).reshape(30, 1024, 128)
    hist = np.zeros((1024*128, 17), dtype=np.int32)
    for row, word in enumerate(words):
        taps = [np.roll(abs(grid[row]), k, axis=1).ravel()
                for k, sign in enumerate(later(word)) if sign]
        counts = np.stack(taps)
        for a in range(17):
            hist[:, a] += (counts == a).sum(axis=0, dtype=np.int32)
    assert np.all(hist.sum(axis=1) == 930) and np.all(hist[:, [1, 2, 4]] > 0)
    magnitudes = np.arange(17, dtype=np.int32)
    variances = hist @ (magnitudes**2)
    assert (variances.min(), variances.max()) == (21280, 32586)
    _lift_mass(hist)
    _projection(grid, words)
    residues = (magnitudes[:, None]*np.arange(1, 65, dtype=np.int32)+64) % 128 - 64
    lower = (hist @ (residues**2)).min(axis=0)
    assert lower[0] == 21280 and lower[1:].min() == 85120
    assert 9*21280 > 5*2*128**2 and 9*85120 > 20*2*128**2
    assert sum(Fraction(5**i, factorial(i)) for i in range(8)) > 100
    assert 1912**2 > 2*32586*50
    assert Fraction(1, 1) - Fraction(2, 100) - Fraction(126, 100**4) > Fraction(97, 100)
    assert 8*(Fraction(97, 12800) - Fraction(2, 2**50)) > Fraction(1, 20)
    e = _response(work)
    g = [(224*(80 <= j < 272) + sum(e[3072+j:5712:512]) + 49)//50 for j in range(512)]
    prices = [_prices(j >= 80) for j in range(512)]
    base = [a[b+(28672+49)//50] for a, b in zip(prices, g)]
    jumps = sorted(a[b+(32672+49)//50]-c for a, b, c in zip(prices, g, base))
    assert min(jumps) >= 0 and sum(base) == 459058607309
    assert sum(base) + sum(jumps[:67]) == 499557200917 > 499200000000
    room = 499200000000 - sum(a[b] for a, b in zip(prices, g))
    delta = sorted(a[b+1167]-a[b] for a, b in zip(prices, g))
    assert sum(delta[:21]) <= room < sum(delta[:22])
    expected = 512*Fraction(9408-3999, 28672-3999)
    assert (expected-66)/(512-66) > Fraction(1, 10)
    raw = np.array(list(_raw(x, words)), dtype=np.int64)
    low = (raw+8) % 16 - 8
    assert 136**2 < variances.min()
    assert _bounds("low plus 128", g, _energies(low+128)[1].tolist()) == (
        2096497245441, 261632, 251462, 251462)
    assert _costs(g, _energies(raw)[1].tolist()) == 75208853047
    print("relaxed joint price and 67 rows", 67*491, "probability above 1/200")


def _run():
    _check_small()
    rng = Random(69)
    words = [rng.getrandbits(129) for _ in range(30)]
    with TemporaryDirectory() as folder:
        for dense in (False, True):
            dest = Path(folder) / str(dense)
            dest.mkdir()
            if dense:
                x = _layout(dest)
            else:
                _trace(dest)
                x = _read(dest / "prefix.i8", "b")
            assert _price(x, words, dense) == (118657 if dense else 109336)
            if not dense:
                _joint_obstruction(x, words, dest)


if __name__ == "__main__":
    _run()
