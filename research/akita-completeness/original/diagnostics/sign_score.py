from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import ceil, floor
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

import joint_gate
import numpy as np
import residual_tape
from band_rows import _response
from joint_load import _raw
from joint_masks import _GROUPS, _PARTIAL, _rows
from physical import later
from shared import _read
from sign_carry import _independent
from sign_center import _CHARGE, _LIMIT, _MEAN, _envelope, _margin, _price
from sign_energy import _encode, _forms, _linear

assert __debug__
_ROW = 25
_SIZE = 8
_BASIS = [1 << k for k in range(_SIZE)]
_TRIES = range(1 << _SIZE)


def _energies(y):
    low = (y + 8) % 16 - 8
    middle = (y + 136) // 16 % 16 - 8
    high = (y + 136) // 256
    assert np.array_equal(y, low + 16 * middle + 256 * high)
    assert np.abs(y).max() <= 14880
    weights = np.array([1, 2, 2, 2] * 32, dtype=np.int64)
    planes = np.stack([v**2 @ weights for v in (low, middle, high)], axis=1)
    return planes[:, 0], planes.reshape(6, 512).sum(axis=0)


def _completions(x, words):
    original = np.array(list(_raw(x, words)), dtype=np.int64)
    low, columns = _energies(original)
    indices = range(_ROW * 31, _ROW * 31 + _SIZE)
    forms = list(_forms(x, words))
    restricted = [_encode((v >> i) & 1 for i in indices) for v in forms]
    picks = _independent(restricted + _BASIS)[0]
    assert len(picks) == _SIZE
    basis = [(restricted + _BASIS)[i] for i in picks]
    assert {_linear(basis, i) for i in _TRIES} == set(_TRIES)
    ranks = len(_independent(forms)[0]), sum(i < len(forms) for i in picks)
    print("full rank, restricted rank", *ranks)
    assert ranks in ((929, 8), (80, 0))
    row = np.array(x, dtype=np.int64).reshape(30, 1024, 128)[_ROW]
    changes = []
    for i, e in enumerate(later(words[_ROW])):
        if e:
            delta = -2 * e * np.roll(row, i, axis=1)
            delta[:, :i] *= -1
            changes.append(delta)
    out = []
    for mask in _TRIES:
        y = original.copy()
        for k in range(_SIZE):
            if mask >> k & 1:
                y += changes[k]
        lo, col = _energies(y)
        assert np.all((lo - low) % 4 == 0)
        assert _encode(((lo - low) // 4 % 2).tolist()) == _linear(restricted, mask)
        out.append(col.tolist())
    assert out[0] == columns.tolist()
    flipped = list(words)
    flipped[_ROW] ^= (1 << _SIZE) - 1
    assert np.array_equal(y, np.array(list(_raw(x, flipped))))
    return out, basis


def _increments(rows, basis):
    indices = list(_TRIES)
    output = []
    for v in basis:
        children = [
            [i for i in indices if (i & v).bit_count() % 2 == b] for b in (0, 1)
        ]
        assert len(children[0]) == len(children[1])
        sums = [
            [sum(r) for r in zip(*(rows[i] for i in child), strict=True)]
            for child in children
        ]
        output.append([F(a - b, len(indices)) for a, b in zip(*sums, strict=True)])
        indices = children[0]
    assert indices == [0]
    for j, ds in enumerate(zip(*output, strict=True)):
        assert sum(ds) + F(sum(r[j] for r in rows), len(rows)) == rows[0][j]
    return output


def _allowance(ds, rates):
    return min(
        (129 + sum(min(abs(q * d), (q * d) ** 2 / 2) for d in ds)) / q for q in rates
    )


def _weights(g, width):
    return [
        _price(j >= 80, z, _MEAN + width) - _price(j >= 80, z, _MEAN - width)
        for j, z in enumerate(g)
    ]


def _costs(g, rs):
    return sum(
        _price(j >= 80, z, t) for j, (z, t) in enumerate(zip(g, rs, strict=True))
    )


def _columns():
    return [F(1, 2**i) for i in range(7)]


def _rates():
    return [F(2**i, 8 * 10**9) for i in range(8)]


def _scores(g, rows, basis):
    inc = _increments(rows, basis)
    delta = [ceil(_allowance(ds, _columns())) for ds in zip(*inc, strict=True)]
    print(
        "suffix columns, base only",
        _envelope(g, delta, 0),
        "range",
        min(delta),
        max(delta),
    )
    assert 512 * 7 + 2 * 8 + 3 <= 4096
    for width in (2000, 6000):
        weights = _weights(g, width)
        ds = [
            sum(a * r for a, r in zip(weights, v, strict=True)) / (2 * width)
            for v in inc
        ]
        print("half width, suffix allowance", width, ceil(_allowance(ds, _rates())))


@lru_cache(maxsize=256)
def _digit_table(D, width):
    return tuple(
        int.from_bytes(
            b"".join((v * v).to_bytes(width // 8, "little") for v in digit), "little"
        )
        for digit in zip(
            *(
                ((y + 8) % 16 - 8, (y + 136) // 16 % 16 - 8, (y + 136) // 256)
                for y in range(-D, D + 1, 2)
            ),
            strict=True,
        )
    )


def _letter_path(coeff, ids, width):
    d = sum(map(abs, coeff))
    assert d <= 14880 and width >= len(coeff) + 12
    k = sum(max(c, 0) for c in coeff)
    mask = (1 << width) - 1
    for b, z in enumerate(_digit_table(d, width)):
        at = k
        prev = (z >> (width * at)) & mask
        for n, (i, c) in enumerate(
            zip(reversed(ids), reversed(coeff), strict=True), start=1
        ):
            z += z >> (width * abs(c))
            at -= max(0, c)
            new = (z >> (width * at)) & mask
            yield b, i, n, prev * 2 - new
            prev = new


def _counts(x, words, order):
    assert sorted(order) == list(range(930))
    cachegrid = {}
    x = np.array(x, dtype=np.int64).reshape(30, 1024, 128)
    taps = [(r, a, e) for r, w in enumerate(words) for a, e in enumerate(later(w)) if e]
    moves = [[0 for j in range(512)] for i in range(930)]
    for pos in range(1024):
        key = x[:, pos].tobytes()
        if key not in cachegrid:
            active = (x[:, pos] != 0).any(axis=1)
            ids = [i for i in order if active[taps[i][0]]]
            vectors = []
            for i in ids:
                r, a, e = taps[i]
                v = e * np.roll(x[r, pos], a)
                v[:a] *= -1
                vectors.append(v)
            parts = [[0] * 930 for _ in range(3)]
            for letter, vals in enumerate(zip(*vectors, strict=True)):
                coeff = [int(y) for y in vals if y]
                indices = [i for i, y in zip(ids, vals, strict=True) if y]
                if not indices:
                    continue
                width = ((len(coeff) + 12 + 7) // 8) * 8
                w = 1 + (letter % 4 != 0)
                for b, i, n, change in _letter_path(coeff, indices, width):
                    parts[b][i] += w * change << (930 - n)
            cachegrid[key] = parts
        for b, part in enumerate(cachegrid[key]):
            j = (3 * pos + b) % 512
            for i, delta in enumerate(part):
                if delta:
                    moves[i][j] += delta
    return [moves[i] for i in order]


def _pair_fee_below(moves, order, i, j, gap, limit):
    total = 0
    for t in order:
        z = abs(moves[t][i] + moves[t][j])
        total += min(2 * gap * z, 258 * z * z)
        if total >= limit:
            return False
    return True


def _edge_capacity(moves, cols, mu):
    unit = 1 << 930
    assert all((x * unit).denominator == 1 for x in mu)
    means = [int(x * unit) for x in mu]
    order = sorted(
        range(930), key=lambda k: sum(abs(u) for u in moves[k]), reverse=True
    )
    edges = [
        (i, j) for i, j in combinations(range(512), 2) if cols[i] + cols[j] >= 58302
    ]
    common = []
    detected = 0
    for i, j in edges:
        gap = 58302 * unit - means[i] - means[j]
        if gap <= 0:
            common.append((i, j))
        elif _pair_fee_below(moves, order, i, j, gap, gap * gap + 1):
            detected += 1
    matched = set()
    for i, j in common:
        if i not in matched and j not in matched:
            matched.update((i, j))
    lower = len(matched) // 2 * 11910
    excess = sum(max(0, x - _MEAN * unit) for x in means)
    assert (
        9 * _CHARGE * unit < lower * unit <= excess
        and 511 * 9 * _CHARGE // 11910 == 3243
    )
    print(
        "hits, no positive mean gap, detected, matching size, required excess, actual excess rounded down",
        2 * len(edges),
        2 * len(common),
        2 * detected,
        len(matched) // 2,
        lower,
        excess // unit,
    )
    assert (len(edges), len(common), detected, len(matched)) == (58272, 52157, 0, 344)
    for h in (11910, 5955):
        positive = sum(
            _pair_fee_below(moves, order, i, j, h * unit, (2 * 11910 - h) * h * unit**2)
            for i, j in edges
        )
        print("h and positive edge demands", h, 2 * positive)
        assert 2 * positive == (0 if h == 11910 else 546)


def _full_path(x, words, rows, g):
    tail = list(range(_ROW * 31, _ROW * 31 + _SIZE))
    suffix = [i for i in range(930) if i not in tail] + tail
    first = sorted(range(930), key=lambda i: i // 31 != _ROW)
    last = sorted(range(930), key=lambda i: i // 31 == _ROW)
    mu = None
    price = _costs(g, rows[0])
    for name, order in (("suffix", suffix), ("first", first), ("last", last)):
        moves = _counts(x, words, order)
        if order == suffix:
            assert _increments(rows, _BASIS) == [
                [F(z, 1 << 930) for z in v] for v in moves[-_SIZE:]
            ]
        center = [F(sum(v), 1 << 930) for v in zip(*moves, strict=True)]
        candidate = [r - d for r, d in zip(rows[0], center, strict=True)]
        if mu is None:
            mu = candidate
        assert candidate == mu
        if order == suffix:
            _edge_capacity(moves, rows[0], mu)
        delta = [
            _allowance([F(v, 1 << 930) for v in col if v], _columns())
            for col in zip(*moves, strict=True)
        ]
        upper = _costs(g, [floor(a + b) for a, b in zip(mu, delta, strict=True)])
        print(
            name,
            "U, minimum and maximum means rounded out, price at means, individual",
            price,
            floor(min(mu)),
            ceil(max(mu)),
            _costs(g, mu),
            upper,
        )
        for width in (2000, 6000):
            weights = _weights(g, width)
            ds = [
                F(
                    sum(a * r for a, r in zip(weights, v, strict=True)),
                    (2 * width) << 930,
                )
                for v in moves
            ]
            allow = _allowance(ds, _rates())
            print(
                "half width, increase over mean, allowance, slack",
                width,
                ceil(sum(ds)),
                ceil(allow),
                floor(_LIMIT - price + sum(ds) - allow),
            )


def _run(work, dense):
    if dense:
        x = joint_gate._layout(work)
    else:
        residual_tape._trace(work)
        x = _read(work / "prefix.i8", "b")
    _replay(work, x, dense)


def _replay(work, x, dense):
    raw = np.asarray(x, dtype=np.int8).reshape(-1, 128)
    products = raw[15808 : 15808 + 109 * 128].reshape(109, -1)
    live = (products != 0).any(axis=1)
    donors = [
        sum(int(live[v]) for _, v in _rows(a, b) if v not in _PARTIAL)
        for a, b in _GROUPS
    ]
    print("nonzero whole products by interval", donors)
    assert min(donors) >= 1
    e = _response(work)
    g = [
        (224 * (80 <= j < 272) + sum(e[3072 + j : 5712 : 512]) + 49) // 50
        for j in range(512)
    ]
    rng = Random(69)
    words = [rng.getrandbits(129) for _ in range(30)]
    rows, basis = _completions(x, words)
    price = _costs(g, rows[0])
    assert price == (409307275505 if dense else 75208853047)
    print("offsets and U", min(g), max(g), price)
    if not dense:
        print("nine-grid allowance", _margin(g, 9 * _CHARGE))
    for label, order in (("ordinary", _BASIS), ("affine", basis)):
        print(label, order)
        _scores(g, rows, order)
    if dense:
        _full_path(x, words, rows, g)


if __name__ == "__main__":
    for dense in (False, True):
        with TemporaryDirectory() as folder:
            _run(Path(folder), dense)
