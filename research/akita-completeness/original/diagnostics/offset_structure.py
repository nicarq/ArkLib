from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

import dense
import joint_gate
import residual_tape
from band_rows import _bounds
from joint_load import _raw
from joint_masks import _GROUPS, _rows
from mask_middle import _energy, _planes
from offset_tile import _profile
from polynomial import Q
from shared import _read
from shift_budget import _grid, _prices
from window_gram import _observe

assert __debug__


def _budget():
    density = F(1001, 1000)
    assert F(2**32, Q) ** 4096 < density
    for n, r, t in ((125, 57, 59), (61, 29, 30)):

        def risk(k, n=n):
            return density * F(comb(n, 2 * k), 16 ** ((128 - 2 * k) * (n - 2 * k)))

        assert risk(r) < F(1, 2**564)
        assert risk(t) < F(1, 2**242)
    err = 2 * (F(256, 2**187) + F(1, 2**20479) + F(2, 2**4700) + F(1, 2**511)) + F(
        4, 2**28670
    )
    assert F(2, 2**40959) < err < F(1, 2**177)
    pair = 9 * (err + 2**80 * (F(1, 2**258) + F(1, 2**282)))
    single = 9 * (F(1, 2**242) + density * F(1, 2 ** (129 + 43))) + F(1, 2**320)
    stack = F(1, 2**178)
    assert (pair + single + stack) * 512 * 511 < F(1, 2**150)
    assert 9 * density * 512 * 511 * F(1, 2 ** (129 + 42)) > F(1, 2**150)
    assert F(127, 2**145) - F(2, 2**150) == F(2031, 2**149)
    for d, expected in [(32, -75284), (39, -48028), (40, -44108), (41, -40164)]:
        o = [5200 * (j < 240) + 224 * (80 <= j < 272) for j in range(512)]
        r = [590 if j % 4 == 0 else 572 for j in range(512)]
        score = _profile(o, r, d, 1024, 1038)
        assert score == expected and score > -168 * 64 * 16
        assert (score <= -43 * 64 * 16) == (d <= 40)
        _grid.cache_clear()
        print("tile deficit", d, "sixteenths", score, flush=True)


def _control():
    masks = tuple(product((-1, 1), repeat=2))
    cells = tuple(product(range(2), repeat=2))

    def mat(x, y, a, b):
        return tuple(
            (
                a[0] * i - a[1] * j + b[0] * k - b[1] * l,
                a[1] * i + a[0] * j + b[1] * k + b[0] * l,
            )
            for (i, j), (k, l) in zip(x, y, strict=True)
        )

    diagonal = off = trials = 0
    for grid in product(cells, repeat=6):
        x = grid[:3]
        y = grid[3:]
        left = mat(x, y, (1, 1), (-1, 1))
        counts = [mat(x, y, a, b) == left for a, b in product(masks, repeat=2)]
        h = sum(counts)
        diagonal += h
        off += h * (h - 1)
        trials += len(counts)
        assert (h == 1) or _rank([a + b for a, b in zip(x, y, strict=True)]) <= 2
    assert (trials, diagonal, off) == (65536, 4587, 1990)
    assert F(diagonal, trials) ** 2 <= F(diagonal + off, 16 * trials)
    assert F(off, 16 * trials) <= F(15, 16) * F(1, 2**6)
    print("reduced trials, diagonal, off diagonal", trials, diagonal, off, flush=True)


def _rank(cols):
    basis = {}
    p = 257
    for col in cols:
        x = [v % p for v in col]
        for k, y in basis.items():
            c = x[k]
            if c:
                x = [(a - c * b) % p for a, b in zip(x, y, strict=True)]
        if any(x):
            i = next(i for i, a in enumerate(x) if a)
            scale = pow(x[i], -1, p)
            basis[i] = [v * scale % p for v in x]
        if len(basis) == len(x):
            break
    return len(basis)


def _row(x, r):
    return [x[k : k + 128] for k in range(131072 * r, 131072 * (r + 1), 128)]


def _sample(work):
    x = joint_gate._layout(work)
    distinct = {
        tuple(
            x[i + 128 * t : i + 128 * (t + 1)].tobytes()
            for i in range(0, len(x), 131072)
        )
        for t in range(960, 1024)
    }
    assert len(distinct) == 12
    assert (19, 36) in _rows(960, 1024) and (24, 76) in _rows(960, 1024)
    assert (89, 1564, 2, 2) in dense.ROWS and (266, 722, 0, 8) in dense.ROWS
    assert 6 * 1564 // 256 == (6 * 1564 + 5) // 256 == 36
    assert (16768 + 11 * 266) // 256 == (16768 + 11 * 266 + 10) // 256 == 76
    print("last group, distinct complete positions", len(distinct), flush=True)
    residual_tape._trace(work)
    x = _read(work / "prefix.i8", "b")
    rows = [_row(x, r) for r in (16, 17)]
    w = _observe([a + b for a, b in zip(*rows, strict=True)])
    assert _rank(w) == 256
    rng = Random(69)
    y = list(_raw(x, [rng.getrandbits(129) for _ in range(30)]))
    for cols in (rows[0], y):
        ranks = [_rank(_observe(cols[a:b])) for a, b in _GROUPS]
        assert ranks == [61] + [125] * 7 + [61]
    print("stack 256, observed ranks", ranks, flush=True)


@cache
def _digit(q):
    k, a, b = {10000: (6, 6, 64), 4750: (4, 16, 66), 4300: (4, 16, 116)}[q]
    x = [0] * 128
    w = 0
    for i in sorted(range(128), key=lambda i: i % 4):
        x[i] = k - 1 if w < a else k if w < a + b else k + 1
        w += 1 + (i % 4 != 0)
    assert _energy(x) == q
    return x


def _sim():
    for variant in [False, True]:
        rng = Random(68)
        row = []
        for t in range(1024):
            x = [
                a + 16 * b
                for a, b in zip(
                    _digit(10000),
                    _digit(4750 if (3 * t + 1) % 4 == 0 else 4300),
                    strict=True,
                )
            ]
            if variant:
                x = [u * rng.choice((-1, 1)) for u in x]
            row.append(x)
        r = [0] * 512
        for t, z in enumerate(row):
            for b, plane in enumerate(_planes(z)):
                r[(3 * t + b) % 512] += _energy(plane)
        assert r == [29500 if j % 4 == 0 else 28600 for j in range(512)]
        rank = _rank(_observe(row))
        assert rank == (128 if variant else 1)
        g = [671 if j % 4 == 0 else 300 for j in range(512)]
        assert sum(_prices(j >= 80)[a + 583] for j, a in enumerate(g)) == 485472079012
        assert _bounds(f"window rank {rank}", g, r) == (
            501187423292,
            16256,
            15232,
            15232,
        )


if __name__ == "__main__":
    _control()
    _sim()
    _budget()
    with TemporaryDirectory() as folder:
        _sample(Path(folder))
