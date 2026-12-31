import sys
from fractions import Fraction as Q
from pathlib import Path
from random import Random

import numpy as np

_here = Path(__file__).resolve().parent
sys.path[:0] = [str(_here), str(_here.parent / "breadth"), str(_here.parent), str(_here.parents[1] / "l3")]
import e
from physical import later
from stock import _witness, _trace, _layout
from table import build

assert __debug__


def _tilt():
    ratios = []

    def check(energy, s, t):
        delta = 5 if s >= 315 else 0 if s > 215 else -5
        a, b = [Q(10000 - min(v + delta, 430), 10000) for v in (s, t)]
        ratios.append(2 / (a**-17 + b**16))
        return [energy * 10**7]

    build(check)
    factor = Q(961, 1000)
    assert max(ratios) < factor
    print('tilt factors checked', len(ratios), 'maximum', float(max(ratios)))
    return factor


def _partial():
    e._moments()
    count, offset, tilt, weights = e._CASES[0]
    _, bound = e._intercept(e._guide(count, offset), tilt, weights)
    assert bound == 475858661
    return _tilt() * Q(bound, 10**9)


def _terms(z, r):
    lo, hi = -528,495

    def hit(a):
        return (a < lo) | (a > hi)

    a = np.abs(r).max() <= 512
    b = not hit(z).any()
    plus = hit(z + r)
    minus = hit(z - r)
    safe = a and b
    if safe:
        assert not np.any(plus & minus)
    return [int(t) for t in (a, b, safe,not plus.any(),not minus.any(),
            safe and plus.any() and minus.any(),safe and (plus.any() != minus.any()),
            safe and not plus.any() and not minus.any())]


def _sample(x):
    rng = Random(15491)
    totals = np.zeros(8, dtype=np.int64)
    for _ in range(256):
        parts = np.zeros((2, 512, 128), dtype=np.int16)
        for n, row in enumerate(x):
            z = parts[n // 6]
            for k, v in enumerate(later(rng.getrandbits(129))):
                if v:
                    z[:, k:] += v * row[:, :128-k]
                    z[:, :k] -= v * row[:, 128-k:]
        totals += _terms(parts[1], parts[0])
    assert totals[2] == totals[5:].sum()
    return totals


def _cohorts(energies):
    return np.roll(energies[:3072:3], -448).reshape(8, 128).sum(axis=1)


def _alternative():
    sizes = np.full((6, 512), 48, dtype=np.int64)
    sizes.ravel()[::3] = np.repeat([28, 29], 512)
    assert np.all(sizes.sum(axis=0) == 249)
    assert _cohorts(sizes.ravel() * 196).max() == 128 * 196 * 29


def _run():
    from tempfile import TemporaryDirectory
    _alternative()
    r = _partial()
    early = Q(47198061, 10**10)
    suffix = Q(4925614, 10**7)
    joint = (1 - r / (1 - early)) * (1 - suffix - 3 * Q(1, 2**149))
    assert r / (1 - early) < Q(46, 100)
    assert Q(54, 100) * (1 - suffix - 3 * Q(1, 2**149)) > Q(27401, 100000)
    local = (1 - Q(961, 1000) * Q(329705905, 10**9)) * (1 - Q(126574931, 10**9))
    assert local - Q(30, 10**8) > Q(59, 100)
    print('fresh R upper', float(r), 'both lower', float(joint))
    for h, build_witness in enumerate((_trace,_layout)):
        if len(sys.argv) > 1:
            x = _witness(Path(sys.argv[1]) / str(h), h)
        else:
            with TemporaryDirectory() as folder:
                build_witness(Path(folder))
                x = _witness(Path(folder),h)
        energies = (x.astype(np.int64)**2).sum(axis=2).ravel()
        groups = _cohorts(energies)
        assert (int(groups.min()), int(groups.max())) == [(613917, 624440), (1333030, 1551374)][h]
        print("low squares", h, *groups)
        totals = _sample(x)
        print(h, *totals, flush=True)
        assert list(totals) == [[256, 256, 256, 237, 232, 2, 39, 215],
                                [253, 256, 253, 219, 230, 4, 51, 198]][h]


if __name__ == '__main__':
    _run()
