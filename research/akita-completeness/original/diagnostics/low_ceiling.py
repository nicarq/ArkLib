import sys
from fractions import Fraction as Q
from math import comb
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from band_rows import _response
from direct_baseline import SCALE, L3, P, _read_prices, cos_range, exp_up
from joint_gate import _layout
from joint_load import _raw
from physical import later
from residual_tape import _trace
from shared import _read

assert __debug__


def _moment(x, d, prices):
    assert d.sum() >= 24931 * 512
    for table in (prices, [int(r.split()[1]) for r in (L3 / "direct11.txt").read_text().splitlines()]):
        assert table[-1] == 512 * SCALE
        for i in range(172032 // 50 + 2):
            assert table[min(i, len(table) - 1)] >= 977000000 + 170000 * (50 * i - 54500)
    grid = np.asarray(x, dtype=np.int32).reshape(30, 1024, 128)
    assert abs(grid).max() <= 16
    assert (grid**2).sum(axis=2).max() <= 6638
    columns = np.ascontiguousarray(grid.transpose(1, 0, 2)).reshape(1024, -1)
    assert columns.shape[1] * 16**2 < 2**31
    gram = columns @ columns.T
    drop = np.sort(grid**2, axis=2)[:, :, -2:].sum(axis=(0, 2))
    diagonal = gram.diagonal() - 2 * drop
    lower = diagonal[:, None] + diagonal[None, :] - 2 * abs(gram)
    assert lower[np.triu_indices(1024, k=1)].min() == 153517

    for v in range(33):
        lo, hi = cos_range(v, 256)
        assert 0 <= lo and 3500 * (P - hi) >= P * v**2
    rho = Q(22, 25)
    assert Q(comb(126, 31), 2**98) >= rho
    rate = Q(31, 126 * 3500)
    assert 4 * 6638 * rate < 2
    assert (1 - rho + rho * Q(exp_up(Q(-2)), P)) * exp_up(Q(7, 5)) <= P
    moment = Q(1, 1024) + Q(1023, 1024) * Q(exp_up(-Q(7, 10) * rate * 153517), P)
    cut = Q(17, 25)
    fail = Q(47198061, 10**10)
    assert 1 - fail - moment / cut**2 > Q(992, 1000)
    assert all((16 * m + 8)**2 <= 342 * m*m + 234 for m in range(9))
    middle = ((1 - cut) * 2 * 128**2 / 10 - 234) / 342
    energy = 24931 + 28672 + 448 * middle
    assert 977000000 + 170000 * (energy - 54500) >= SCALE
    print("second moment below", Q(1501, 10**6), "saturated pass above 0.992")
    assert moment < Q(1501, 10**6)


def _convex(prices):
    width = 224
    domain = np.arange(172033)
    indices, r = divmod(domain, width)
    table = np.asarray(prices, dtype=np.int64)

    def cost(e):
        return table[np.minimum((e + 49) // 50, len(table) - 1)]

    knots = cost(width * np.arange(770) + 50)

    def chord():
        return (width - r) * knots[indices] + r * knots[indices + 1]

    gaps = np.maximum(0, cost(domain) - chord() // width)
    np.maximum.at(knots, indices, knots[indices] + gaps)
    np.maximum.at(knots, indices + 1, cost((indices + 1) * width + 50) + gaps)
    for j in range(2, len(knots)):
        knots[j] = max(knots[j], 2 * knots[j - 1] - knots[j - 2])
    assert np.diff(knots).min() >= 0 and np.diff(knots, 2).min() >= 0
    assert np.all(chord() >= width * cost(domain))
    return cost(domain), (chord() + width - 1) // width


def _sign_sample(x, words, rng, first, d, raw, convex):
    taps = [(r, k, v) for r, word in enumerate(words) for k, v in enumerate(later(word)) if v]
    assert len(taps) == 930
    grid = np.array(x, dtype=np.int8).reshape(30, 1024, 128)
    signs = np.asarray([[v for _, _, v in taps]] + [
        [1 - 2 * rng.getrandbits(1) for _ in taps] for _ in range(255)
    ], dtype=np.float32)
    values = np.empty((len(signs), 1024, 128), dtype=np.int16)
    block = np.empty((930, 32, 128), dtype=np.float32)
    for i in range(0, 1024, 32):
        for row, (r, k, _) in zip(block, taps, strict=True):
            row[:, k:] = grid[r, i:i+32, :128-k]
            row[:, :k] = -grid[r, i:i+32, 128-k:]
        batch = signs @ block.reshape(930, -1)
        assert np.max(np.abs(batch)) <= 14880 and np.array_equal(batch, np.rint(batch))
        values[:, i:i+32] = batch.reshape(len(signs), 32, 128)
    assert np.array_equal(first, values[0])
    weights = np.tile([1, 2, 2, 2], 32)
    results = []
    for y in values:
        if y.min() < -2184 or y.max() > 1911:
            results.append([0, 0, 0])
            continue
        cells = (_digits(y)**2).reshape(6, 512, 128).astype(np.int32)
        energy = (cells @ weights).sum(axis=0)
        row = [int(raw[energy + d].sum()) * 224]
        for step in (0, 20):
            joined = sum(np.roll(cell, j * step, axis=1) for j, cell in enumerate(cells))
            row.append(int((convex[d[:, None] + 224 * joined] @ weights).sum()))
        results.append(row)
    for values in zip(*results, strict=True):
        scale = 512 * 224 * SCALE
        print("sample total, scale, counts at least one", sum(values), scale * len(values),
              sum(v >= scale for v in values))


def _digits(y):
    return np.stack(((y+8) % 16 - 8, (y+136) // 16 % 16 - 8, (y+136) // 256), axis=1)


def _replay(name, x, d, tables):
    raw, convex = tables
    rng = Random(69)
    words = [rng.getrandbits(129) for _ in range(30)]
    y = np.array(list(_raw(x, words)), dtype=np.int64)
    assert -2184 <= y.min() <= y.max() <= 1911
    digits = _digits(y)
    cells = (digits**2).reshape(6, 512, 128)
    weights = np.tile([1, 2, 2, 2], 32)
    energy = (cells @ weights).sum(axis=0)
    columns = np.arange(512)
    low = (cells[columns % 3, columns] + cells[columns % 3 + 3, columns]) @ weights
    source = ((digits[:, 0, :]**2) @ weights).reshape(2, 512).sum(axis=0)
    assert np.array_equal(low, source[(171 * columns) % 512])
    assert int(convex.max()) * 512 * 224 < 2**63
    exact = int(raw[energy + d].sum())
    worst = int(raw[energy - low + 28672 + d].sum())
    print(name, "full and maximum low", exact, worst, "over", SCALE * 512)
    for step in (0, 20):
        joined = sum(np.roll(cell, j * step, axis=1) for j, cell in enumerate(cells))
        assert np.array_equal(joined @ weights, energy)
        for size in (1, 2, 4, 128):
            parts = joined.reshape(512, size, -1)
            sites = weights.reshape(size, -1)
            mass = sites.sum(axis=0)
            total = (parts * sites).sum(axis=1)
            prices = convex[d[:, None] + (224 * total + mass - 1) // mass]
            charge = int((prices @ mass).sum())
            assert exact * 224 <= charge
            print("shift, sites per cell, numerator over", SCALE * 512 * 224, step, size, charge)
    _sign_sample(x, words, rng, y, d, raw, convex)


def _main():
    prices = _read_prices()
    tables = _convex(prices)
    for name in ("first", "dense"):
        with TemporaryDirectory() as tmp:
            work = Path(tmp)
            if name == "first":
                _trace(work)
                x = _read(work / "prefix.i8", "b")
            else:
                x = _layout(work)
            e = _response(work)
            d = np.array([sum(e[3072+j::512]) for j in range(512)], dtype=np.int64)
            if name == "first":
                _moment(x, d, prices)
            _replay(name, x, d, tables)


if __name__ == "__main__":
    _main()
