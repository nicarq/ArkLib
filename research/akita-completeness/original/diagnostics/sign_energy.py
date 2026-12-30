from collections import Counter
from functools import reduce
from itertools import product
from operator import xor
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

import joint_gate
import residual_tape
from band_rows import _bounds, _response
from joint_load import _raw
from joint_masks import _GROUPS
from mask_middle import _T, _energy, _planes
from physical import later
from shared import _read
from sign_carry import _independent, _radius
from sign_difference import _FIELD, _pivot, _reduce

assert __debug__


def _encode(v):
    return sum((c % 2) << j for j, c in enumerate(v))


def _form(parities, units):
    active = units & ~reduce(xor, parities)
    return _encode((v & active).bit_count() for v in parities)


def _linear(forms, x):
    return _encode((v & x).bit_count() for v in forms)


def _representative(forms, label):
    basis = {}
    for i, form in enumerate(forms):
        target = (label >> i) & 1
        while form:
            j = form.bit_length() - 1
            if j not in basis:
                basis[j] = form, target
                break
            a, b = basis[j]
            form ^= a
            target ^= b
        else:
            assert not target
    result = 0
    for j, (row, value) in sorted(basis.items()):
        result |= (value ^ ((row & result).bit_count() % 2)) << j
    assert _linear(forms, result) == label
    return result


def _small():
    for y in range(-2184, 1912):
        (l,), (m,), (h,) = _planes([y])
        delta = int(l == -8)
        eta = int(-m + delta >= 8)
        u, v, w = -l - 16 * delta, -m + delta - 16 * eta, -h + eta
        assert -y == u + 16 * v + 256 * w and -8 <= u <= 7 and -8 <= v <= 7
        assert (-8 <= w <= 7) == (-2184 <= -y <= 1911)

    for taps in product(range(-2, 3), repeat=4):
        rows = [taps[i:] + taps[:i] for i in range(4)]
        forms = [
            _form([_encode([c, d]) for c, d in zip(row, row[::-1], strict=True)], 1)
            for row in rows
        ]
        rank = len(_independent(forms)[0])
        labels = Counter()

        def square(z):
            return ((z + 8) % 16 - 8) ** 2

        def energy(row, signs):
            y = [c * (1 - 2 * ((signs >> i) & 1)) for i, c in enumerate(row)]
            return square(sum(y)) + 2 * square(y[0] - y[1] + y[2] - y[3])

        for x in range(16):
            delta = [(energy(row, x) - energy(row, 0)) % 8 for row in rows]
            assert all(v in (0, 4) for v in delta)
            key = _encode(v // 4 for v in delta)
            assert key == _linear(forms, x)
            assert 0 <= _representative(forms, key) < 16
            labels[key] += 1
        assert len(labels) == 1 << rank and set(labels.values()) == {1 << (4 - rank)}
    print("reduced sign assignments", 625 * 16)


def _forms(x, words):
    masks = [[a for a, e in enumerate(later(word)) if e] for word in words]
    for t in range(1024):
        taps = []
        for r, shifts in enumerate(masks):
            k = 128 * (1024 * r + t)
            v = _encode(x[k : k + 128])
            taps.extend(((v << a) | (v >> (128 - a))) % (1 << 128) for a in shifts)
        yield _form(taps, ((1 << 128) - 1) // 15)


def _energies(x, words):
    low = []
    columns = [0] * 512
    for t, y in enumerate(_raw(x, words)):
        digits = _planes(y)
        low.append(digits[0])
        for k, z in enumerate(digits):
            columns[(3 * t + k) % 512] += _energy(z)
    return low, columns


def _test(work, dense):
    if dense:
        x = joint_gate._layout(work)
    else:
        residual_tape._trace(work)
        x = _read(work / "prefix.i8", "b")
    e = _response(work)
    g = [
        (224 * (80 <= j < 272) + sum(e[3072 + j : 5712 : 512]) + 49) // 50
        for j in range(512)
    ]
    rng = Random(69)
    words = [rng.getrandbits(129) for _ in range(30)]
    forms = list(_forms(x, words))
    pairs = [a ^ b for a, b in zip(forms[:512], forms[512:], strict=True)]
    for rows, rank in zip(
        (forms, pairs), ((80, 68) if dense else (929, 512)), strict=True
    ):
        assert all(v.bit_count() % 2 == 0 for v in rows)
        assert len(_independent(rows)[0]) == rank
        print("equations, rank, Hamming radius", len(rows), rank, _radius(rank, rank))
    mask = (1 << 31) - 1
    ref = [w & ~mask for w in words]
    reference = [_energy(_planes(y)[0]) for y in _raw(x, ref)]
    original, columns = _energies(x, words)

    def label(low):
        diff = [(_energy(row) - a) % 8 for row, a in zip(low, reference, strict=True)]
        assert set(diff) <= {0, 4}
        return _encode(v // 4 for v in diff)

    signs = sum((w & mask) << (31 * r) for r, w in enumerate(words))
    assert label(original) == _linear(forms, signs)
    representative = _representative(forms, label(original))
    if not dense:
        assert representative in {signs, signs ^ ((1 << 930) - 1)}
    else:
        solved = [w | ((representative >> (31 * r)) & mask) for r, w in enumerate(ref)]
        recovered, test = _energies(x, solved)
        assert label(recovered) == label(original)
        _bounds("one solution", g, test)

    assert _bounds("observed", g, columns)[0] == (
        409307275505 if dense else 75208853047
    )
    flipped, columns = _energies(x, [w ^ mask for w in words])
    assert label(flipped) == label(original)
    assert _bounds("reversal", g, columns)[0] == (
        361447661344 if dense else 75248076077
    )
    if dense:
        assert all(v % 8 == 0 for v in x[25 * 1024 * 128 : 26 * 1024 * 128])
        assert not any(v & (mask << (25 * 31)) for v in forms)
        words[25] = ref[25]
        changed, columns = _energies(x, words)
        assert changed == original
        assert _bounds("row 25 positive", g, columns) == (
            1014570846576,
            173388,
            162030,
            162030,
        )
        assert 409307275505 < _T < 1014570846576


def _extend_rank(history, basis, y, delta):
    v = [sum(row) for row in zip(*history[-3:], y, strict=True)]
    r = _reduce(v, basis)
    j = _pivot(r)
    if j is None:
        i = next(i for i in range(128) if i not in basis)
        amount = delta(i)
        y[i] += amount
        r[i] = amount % _FIELD
        j = i
    factor = pow(r[j], -1, _FIELD)
    basis[j] = [(c * factor) % _FIELD for c in r]


def _obstruction():
    ends = {j: b + 3 * (j == 64) for j, b in _GROUPS}
    histories = [[], []]
    rng = Random(69)
    for t in range(1024):
        residue = rng.randrange(8)
        k = (-residue) % 8
        low = [
            4 + int(i % 8 >= 4 and not (i % 8 == 4 and i // 8 < k)) for i in range(128)
        ]
        y = [v + 256 * (i < 32) for i, v in enumerate(low)]
        if t - 3 in ends:
            bases = [{}, {}]
            start = t - 3
            stop = ends[start]
        if 3 <= t < stop:
            _extend_rank(histories[0], bases[0], y, lambda i, low=low: -2 * low[i])
        z = [v - 112 for v in y]
        if 3 <= t < stop:
            _extend_rank(histories[1], bases[1], z, lambda i: 16)
        if t >= 3 and t + 1 == stop:
            assert len(bases[0]) == len(bases[1]) == stop - start - 3
        histories[0].append(y)
        histories[1].append(z)
        l, m, h = _planes(y)
        a, b, c = _planes(z)
        assert a == l and h == c and _energy(l) == 4592 - 9 * k
        assert _energy(l) % 8 == residue and _energy(h) == 56
        assert not any(m) and _energy(b) >= 10950
        assert _energy(z) < _energy(y) <= 3820000
    for label, r in [("cheap ceiling", 9296), ("costly floor", 31070)]:
        u, h, lb, ub = _bounds(label, [506] * 512, [r] * 512)
        assert (u > _T) == (r == 31070)
        assert (u, h) == ((692007193360, 261632) if r == 31070 else (7399457120, 0))
        assert lb == ub == (253440 if r == 31070 else 0)


if __name__ == "__main__":
    _obstruction()
    _small()
    for dense in (False, True):
        with TemporaryDirectory() as folder:
            _test(Path(folder), dense)
