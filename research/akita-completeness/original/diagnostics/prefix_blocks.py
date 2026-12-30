from fractions import Fraction as F
from math import factorial
from pathlib import Path
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory

import numpy as np

from band_rows import _T
from joint_load import _raw
from physical import later
from prefix_count import _offsets, _planes, _WEIGHT
from residual_tape import _trace
from shared import _read
from shift_budget import _prices
from sign_score import _costs

assert __debug__


def _fourier():
    u, v, w = [F(k, 1000) for k in (924, 708, 383)]
    assert 4*u*u-2 > 0 and (4*u*u-2)**2 > 2
    assert 2*v*v > 1 and 0 < 2-4*w*w and (2-4*w*w)**2 < 2
    total = (1+2*(u**40+v**40+w**40))**8
    assert total < F(192, 100) and (2-total)/8**8 > F(1, 2**28)
    assert 1912**2 > 2*32586*56 and 2**18 * F(1, 2**80) < F(1, 2**60)
    assert sum(F(7, 10)**i/factorial(i) for i in range(5)) > 2
    assert 2*21280*2 > 5*128**2 and 2*85120 > 10*128**2
    assert sum(F(5, 2)**i/factorial(i) for i in range(9)) > 12
    loss = F(4, 12) + F(123, 12**4)
    mean = 448*F(sum(i*i for i in range(-8, 8)), 16)*(1-loss)
    assert mean > 6300 and (mean-5500)/(28672-5500)-F(1, 2**60) > F(1, 30)


def _matrix(grid, words):
    taps = np.empty((930, 1024, 128), dtype=np.uint8)
    counts = np.zeros((131072, 17), dtype=np.int32)
    idx = 0
    for row, word in zip(grid, words, strict=True):
        values = np.stack([np.roll(abs(row), k, axis=1) for k, e in enumerate(later(word)) if e])
        assert values.shape == (31, 1024, 128)
        taps[idx:idx+31] = values % 2
        idx += 31
        for i in range(17):
            counts[:, i] += (values == i).sum(axis=0, dtype=np.int32).ravel()
    assert (counts.sum(axis=1) == 930).all()
    residues = (np.arange(17)[:, None]*np.arange(1, 33)+32) % 64 - 32
    distances = (counts @ (residues**2)).min(axis=0)
    assert distances[0] == 21280 and distances[1:].min() == 85120
    assert (counts @ (np.arange(17)**2)).max() == 32586
    return taps


def _bases(work, taps):
    run(['c++', '-std=c++20', '-O3', '-Wall', '-Wextra', '-Werror',
         Path(__file__).with_suffix('.cpp'), '-o', work/'bases'], check=True)
    windows = taps.reshape(930, 8192, 16).transpose(1, 0, 2)
    with (work/'blocks').open('wb') as out:
        for split in range(4):
            for bit in range(2):
                chosen = ((np.arange(16) >> split) & 1) == bit
                np.packbits(windows[:, :, chosen], axis=2).tofile(out)
    with (work/'blocks').open('rb') as data:
        result = run([work/'bases'], stdin=data, text=True, capture_output=True, check=True)
    retried = list(map(int, result.stdout.split()))
    assert retried == [5, 8, 5, 61]
    print('forty bases', 4*16384, 'alternate pairings', retried, flush=True)


def _thresholds(g, taps):
    parity = taps.sum(axis=0, dtype=np.int64) % 2
    low = ((64-15*parity) @ _WEIGHT).reshape(2, 512).sum(axis=0)[171*np.arange(512) % 512]
    assert (low.min(), low.sum()) == (24712, 12957149)
    r = np.arange(21952, 57345)
    tables = np.array([_prices(j >= 80)[s:s+1200] for j, s in enumerate(g)])
    base = sum(int((v[(r+49)//50]-150000*r).min()) for v in tables)
    assert base == -1768803794624
    price = 150000*(int(low.sum())+512*5500)+base
    assert price > _T and 21*28672 + 491*4438 < 512*5500
    assert 2*(24712+4439) == 58302
    delta = sorted(tables[:, 1167]-tables[:, 0])
    assert int(sum(delta[:22])) == 509458709019 > _T-int(tables[:, 0].sum())
    print('relaxed price floor', price, 'required rows', 22)


def _suffix(g, x, words, grid):
    y = np.array(list(_raw(x, words)))
    taps = [(k, e) for k, e in enumerate(later(words[-1])) if e][-10:]
    changes = []
    for k, e in taps:
        delta = -2*e*np.roll(grid[-1].astype(np.int64), k, axis=1)
        delta[:, :k] *= -1
        changes.append(delta)
    split = (np.arange(16)[:, None] >> np.arange(4)) & 1
    caps = np.zeros((4, 4, 512, 48, 2), dtype=np.int32)
    for code in range(1024):
        raw = y+sum(d for i, d in enumerate(changes) if code >> i & 1)
        z = (code & 31).bit_count() % 2 + 2*((code >> 5).bit_count() % 2)
        assert raw.min() >= -2184 and raw.max() <= 1911
        digits = _planes(raw)*_WEIGHT[None, :, None]
        row = digits.transpose(0, 2, 1).reshape(6, 512, 128)
        blocks = row.transpose(1, 0, 2).reshape(512, 48, 16)
        half = blocks @ split
        both = np.stack([half, blocks.sum(axis=-1, keepdims=True)-half], axis=-1)
        caps[z] = np.maximum(caps[z], both.transpose(2, 0, 1, 3))
    for keep in (False, True):
        rows = caps if keep else caps.max(axis=0, keepdims=True)
        for n in (1, 2, 4):
            limits = rows[:, -n:].sum(axis=-1).min(axis=1).sum(axis=-1)
            prices = [_costs(g, r.tolist()) for r in limits]
            assert all((u <= _T) == (keep and n >= 2) for u in prices)
            print('labels', keep, 'splits', n, 'price range', min(prices), max(prices))


def _check(work):
    rng = Random(69)
    words = [rng.getrandbits(129) for _ in range(30)]
    x = _read(work/'prefix.i8', 'b')
    grid = np.asarray(x, dtype=np.int16).reshape(30, 1024, 128)
    g = _offsets(work)
    taps = _matrix(grid, words)
    _bases(work, taps)
    _thresholds(g, taps)
    _suffix(g, x, words, grid)


if __name__ == '__main__':
    _fourier()
    with TemporaryDirectory() as folder:
        _trace(Path(folder))
        _check(Path(folder))
