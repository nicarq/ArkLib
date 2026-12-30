from fractions import Fraction
from math import ceil
from pathlib import Path
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory

import numpy as np

from band_rows import _response, _bounds
from joint_load import _raw
from joint_gate import _layout
from movement_low import _check_low
from physical import later
from residual_tape import _trace
from shared import _read
from shift_budget import _prices
from sign_score import _completions, _costs, _energies

assert __debug__
_UNIT = 1 << 36
_T = 499200000000
_TAIL = list(range(775, 783))
_BASE = [k for k in range(930) if k not in _TAIL]


def _path(exe, x, words, order):
    assert sorted(order) == list(range(930))
    taps = [(r, k, e) for r, w in enumerate(words) for k, e in enumerate(later(w)) if e]
    data = x.tobytes() + np.array(taps, dtype=np.int16)[order].tobytes()
    raw = run([exe], input=data, capture_output=True, check=True).stdout
    planes = np.frombuffer(raw, dtype=np.int64).reshape(931, 2, 3, 512)
    return planes.sum(axis=2)


def _quotes(y, g):
    step = 50 * _UNIT
    out = np.zeros((3, 931, 2), dtype=np.int64)
    for j in range(512):
        v = np.array(_prices(j >= 80), dtype=np.int64)
        k, rem = divmod(y[:, :, j].clip(min=0), step)
        ix = np.minimum(k + g[j], len(v) - 1)
        lo = v[ix]
        hi = v[np.minimum(ix + 1, len(v) - 1)]
        out[0] += np.where(rem, hi, lo)
        a = rem * 16384 // step
        out[1] += lo + (hi - lo) * a // 16384
        out[2] += lo + (hi - lo) * np.where(rem, np.minimum(16384, a + 8192), 0) // 16384
    out[1:, -1] = out[0, -1]
    return out


def _bound(p):
    d = [int(x - z) for x, z in p[1:]]
    root = int(p[0, 0])
    terminal = int(p[-1, 0])
    drift = 2 * (terminal - root) - sum(d)
    best = min(
        (ceil(Fraction(8 * h * (root + 129 * h) + 4 * h * drift
                       + sum(min(4*h*abs(x), x*x) for x in d), 8*h)), h)
        for h in (1 << i for i in range(15, 35))
    )
    return root, drift, best


def _verify_suffix(y, rows):
    for k in range(1, 9):
        for s in range(2):
            subset = rows[s * 2**(k-1)::2**k]
            mean = np.array(subset, dtype=np.int64).sum(axis=0) * (_UNIT // len(subset))
            assert np.array_equal(y[922 + k, s], mean)


def _blocks(sites, start, stop):
    n = len(sites)
    signs = 2 * ((np.arange(1 << n)[:, None] >> np.arange(n)) & 1) - 1
    p = np.cumsum(signs, axis=1)
    weights = np.zeros(n + 1, dtype=np.int64)
    for i in range(start, stop):
        weights[sum(t <= i for t in sites)] += 1 + (i % 4 != 0)
    groups = {}
    for s in range(-n, n + 1, 2):
        rows = p[p[:, -1] == s]
        groups[s] = np.column_stack((np.zeros(len(rows), dtype=np.int64), rows))
    return groups, weights


def _tail(sites, cut):
    mid = len(sites) // 2
    left, wl = _blocks(sites[:mid], 0, sites[mid])
    right, wr = _blocks(sites[mid:], sites[mid], 128)
    below = 0
    for a, x in left.items():
        for b, y in right.items():
            bias = (a + b + 1) // 2
            u = ((bias - x + 8) % 16 - 8)**2 @ wl
            v = ((bias - a - y + 8) % 16 - 8)**2 @ wr
            below += int(np.searchsorted(np.sort(v), cut - u).sum())
    return (1 << len(sites)) - below


def _dense_floor(x, words, g):
    grid = np.array(x, dtype=np.int16).reshape(30, 1024, 128)
    assert np.sort(abs(grid), axis=2)[:, :, -31:].sum(axis=(0, 2)).max() <= 323
    same = np.all(grid[25] == -8, axis=1)
    same &= np.all(grid[:25] == 0, axis=(0, 2))
    same &= np.all(grid[26:] == 0, axis=(0, 2))
    assert same.sum() == 601
    columns = np.zeros((2, 512), dtype=np.int64)
    for i in np.flatnonzero(same):
        columns[0, 3 * i % 512] += 14336
        columns[1, (3 * i + 1) % 512] += 1
    for z, price in ((4889, 499059293559), (4890, 501466327516)):
        assert _costs(g, (columns[0] + z * columns[1]).tolist()) == price
    sites = [i for i, e in enumerate(later(words[25])) if e]
    count = _tail(sites, 4890)
    assert count == 89413744
    print("sufficient row signs", count, "of", 2**31)


def _experiment(work, dense, exe):
    if dense:
        x = _layout(work)
    else:
        _trace(work)
        x = _read(work / "prefix.i8", "b")
    e = _response(work)
    g = [(224 * (80 <= j < 272) + sum(e[3072+j:5712:512]) + 49) // 50 for j in range(512)]
    rng = Random(69)
    words = [rng.getrandbits(129) for _ in range(30)]
    _check_low(x, words, dense)
    rows, _ = _completions(x, words)
    price = _costs(g, rows[0])
    assert price == (409307275505 if dense else 75208853047)
    print("dense" if dense else "first", price)
    results = []
    for name, order in (("suffix", _BASE + _TAIL), ("reversed", _BASE[::-1] + _TAIL)):
        y = _path(exe, x, words, order)
        _verify_suffix(y, rows)
        for p in _quotes(y, g):
            assert p[-1, 0] == price
            quote, drift, (bound, rate) = _bound(p)
            assert (bound < _T) == (not dense)
            print(name, quote, drift, bound, rate, flush=True)
            results.append(bound)
    assert results == (
        [1287243494814, 1285146149951, 1286538591490, 1379002601764, 1376609448672, 1378500609920]
        if dense else [80983742059, 79861679561, 80237140747, 81227287219, 80289324694, 80683956065]
    )
    if dense:
        _dense_floor(x, words, g)
        words[25] |= 2**31 - 1
        y = _path(exe, x, words, _BASE + _TAIL)
        direct = _energies(np.asarray(list(_raw(x, words)), dtype=np.int64))[1]
        assert np.array_equal(y[-1, 0], direct * _UNIT)
        assert _bounds("all negative", g, direct.tolist()) == (
            1130082988467, 175668, 164268, 164268
        )
        for p in _quotes(y, g):
            assert p[-1, 0] == 1130082988467
            initial, drift, estimate = _bound(p)
            print("high", initial, drift, estimate, flush=True)
            results.append(estimate[0])
        assert results[-3:] == [3634493792012, 3629160767385, 3632788476869]


def _run():
    with TemporaryDirectory() as folder:
        work = Path(folder)
        exe = work / "solve"
        run(["c++", "-std=c++20", "-O3", "-Wall", "-Wextra", "-Werror", "-pthread",
             Path(__file__).with_suffix(".cpp"), "-o", exe], check=True)
        for dense in (False, True):
            dest = work / str(dense)
            dest.mkdir()
            _experiment(dest, dense, exe)


if __name__ == "__main__":
    _run()
