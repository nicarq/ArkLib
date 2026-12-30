from pathlib import Path
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory

import numpy as np

from band_rows import _bounds, _response, _T
from joint_gate import _layout
from joint_load import _raw
from movement import _tail
from physical import later
from residual_tape import _trace
from shared import _read
from shift_budget import _prices
from sign_score import _costs, _energies

assert __debug__
_WEIGHT = np.tile([1, 2, 2, 2], 32)
_WIDTH = 1219


def _planes(y):
    return np.stack((((y + 8) % 16 - 8)**2, ((y + 136)//16 % 16 - 8)**2,
                     ((y + 136)//256)**2), axis=-1)


def _columns(planes, weights):
    return (planes * weights[None, :, None]).sum(axis=1).reshape(6, 512).sum(axis=0)


def _offsets(work):
    e = _response(work)
    return [(224*(80 <= j < 272) + sum(e[3072+j:5712:512]) + 49)//50 for j in range(512)]


def _first(work, words):
    _trace(work)
    x = _read(work / 'prefix.i8', 'b')
    g = _offsets(work)
    y = np.array(list(_raw(x, words)))
    grid = np.asarray(x, dtype=np.int64).reshape(30, 1024, 128)
    sites = np.flatnonzero(later(words[-1]))[-10:]
    changes = []
    for k in sites:
        delta = -2 * later(words[-1])[k] * np.roll(grid[-1], k, axis=1)
        delta[:, :k] *= -1
        changes.append(delta)
    maxima = np.zeros((4, 512), dtype=np.int64)
    price = np.zeros(4, dtype=np.int64)
    labels = np.zeros(4, dtype=np.int64)
    current = y.copy()
    previous = 0
    for i in range(1024):
        code = i ^ (i >> 1)
        if i:
            bit = (previous ^ code).bit_length() - 1
            current += (1 if code >> bit & 1 else -1) * changes[bit]
        previous = code
        z = (code & 31).bit_count() % 2 + 2*((code >> 5).bit_count() % 2)
        assert current.min() >= -2184 and current.max() <= 1911
        r = _energies(current)[1]
        maxima[z] = np.maximum(maxima[z], r)
        price[z] = max(price[z], _costs(g, r.tolist()))
        labels[z] += 1
    other = words[:-1] + [words[-1] ^ (previous << 21)]
    assert np.array_equal(current, np.array(list(_raw(x, other))))
    assert (labels == 256).all()
    upper = [_costs(g, row.tolist()) for row in maxima]
    assert max(upper) < _T and 2*maxima.max() < 58302
    print('first', price.tolist(), upper, int(maxima.max()), flush=True)


def _cuts(g, baseline, active):
    lo, hi = 0, 14336
    while lo < hi:
        mid = (lo + hi)//2
        if _costs(g, (baseline + mid*active).tolist()) > _T:
            hi = mid
        else:
            lo = mid+1
    assert _costs(g, (baseline + lo*active).tolist()) > _T
    assert _costs(g, (baseline + (lo-1)*active).tolist()) <= _T
    return lo


def _corridor(b, active, g):
    mult = np.roll(active.reshape(2, -1).sum(axis=0)[np.arange(512)*171 % 512], 1)
    residual = []
    for u in range(-31, 32, 2):
        v = _planes(b + 8*u*active[:, None])
        v[:, :, 1] -= active[:, None] * _planes(8*u)[1]
        residual.append(v)
    lower = _columns(np.minimum.reduce(residual), _WEIGHT)
    upper = _columns(np.maximum.reduce(residual), _WEIGHT)
    assert (upper + 14336*mult).max() <= 50*(_WIDTH-1)
    lo, hi = _cuts(g, upper, mult), _cuts(g, lower, mult)
    assert (lo, hi) == (2401, 3225)
    r = lower + lo*mult
    assert _bounds('floor', g, r.tolist()) == (389038245330, 110890, 101714, 101714)
    return lo, hi, r, upper + (hi-1)*mult


def _envelope(tables, minimum, maximum):
    slope = []
    lower = upper = 0
    for row, low, high in zip(tables, minimum, maximum, strict=True):
        r = np.arange(low, high+1)
        v = row[(r+49)//50]
        a = int(v[-1]-v[0])//max(int(high-low), 1)
        assert 0 <= a <= 512*10**9
        error = v-r*a
        slope.append(a)
        lower += int(error.min())
        upper += int(error.max())
    assert max(slope)*512*60900 + max(abs(lower), abs(upper)) < 2**63
    return slope, lower, upper


def _steps(b, active, sites):
    for start, stop in zip(sites, sites[1:]+[128]):
        w = _WEIGHT[start:stop]
        for u in range(-31, 32, 2):
            v = b[:, start:stop] + 8*u*active[:, None]
            assert abs(v).max() <= 323
            yield [_planes(8*u)[1]*w.sum(), *_columns(_planes(v), w)]


def _dense(work, words):
    x = _layout(work)
    g = _offsets(work)
    grid = np.asarray(x, dtype=np.int64).reshape(30, 1024, 128)
    active = grid[25, :, 0]//-8
    assert active.sum() == 882 and set(active) == {0, 1}
    assert (grid[25] == -8*active[:, None]).all()
    mask = np.array(later(words[25]))
    sites = np.flatnonzero(mask).tolist()
    assert sites[0] == 0 and len(sites) == 31
    y = np.array(list(_raw(x, words)))
    b = y - active[:, None]*8*(mask.sum()-2*mask.cumsum())
    assert _costs(g, _energies(y)[1].tolist()) == 409307275505
    flipped = words.copy()
    flipped[25] ^= 2**31-1
    assert np.array_equal(2*b-y, np.array(list(_raw(x, flipped))))
    lo, hi, minimum, maximum = _corridor(b, active, g)
    tables = np.array([_prices(j >= 80)[s:s+_WIDTH] for j, s in enumerate(g)])
    assert tables.shape == (512, _WIDTH)
    slope, floor, ceiling = _envelope(tables, minimum, maximum)
    rows = [[lo, hi, floor, ceiling], tables.ravel(), slope, *_steps(b, active, sites)]
    data = ''.join(' '.join(map(str, row))+'\n' for row in rows)
    run(['c++', '-std=c++20', '-O3', '-Werror', '-Wall', '-Wextra',
         Path(__file__).with_suffix('.cpp'), '-o', work/'walk'], check=True)
    outputs = [run([work/'walk'], input=str(bit)+'\n'+data, text=True, check=True,
                   capture_output=True).stdout for bit in range(2)]
    assert outputs[0] == outputs[1]
    above, possible, checked, *hits = map(int, outputs[0].split())
    assert (above, possible) == (_tail(sites, hi), _tail(sites, lo))
    assert len(hits) == 64 and (above, possible, checked) == (296772550, 524991990, 36957858)
    assert (sum(hits), min(hits), max(hits)) == (358375861, 5405193, 5724793)
    print('dense', above, possible, checked, sum(hits), hits.index(min(hits)), hits.index(max(hits)))
    print('counts by label', hits)


def _run():
    rng = Random(69)
    words = [rng.getrandbits(129) for _ in range(30)]
    for replay in (_first, _dense):
        with TemporaryDirectory() as folder:
            replay(Path(folder), words)


if __name__ == '__main__':
    _run()
