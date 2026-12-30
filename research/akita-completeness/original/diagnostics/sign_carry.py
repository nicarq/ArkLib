from collections import Counter
from fractions import Fraction
from itertools import accumulate, product
from math import comb
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

import dense
import joint_gate
import residual_tape
from joint_load import _raw
from joint_masks import _GROUPS
from offset_structure import _digit
from physical import later
from shared import _read

assert __debug__
_CAP = 512 * 511


def _independent(nums):
    basis = {}
    picks = []
    for i, y in enumerate(nums):
        while y:
            k = y.bit_length() - 1
            if k not in basis:
                basis[k] = y
                picks.append(i)
                break
            y ^= basis[k]
    return picks, tuple(basis)


def _translate(x, width):
    y = 0
    for i in range(width):
        if (x >> i) & 1:
            j = i
            while True:
                y ^= 1 << j
                if not j:
                    break
                j = (j - 1) & i
    return y


def _volume(n, h):
    return sum(comb(n, i) for i in range(h + 1))


def _grid():
    cols = []
    for i in range(128):
        v = dense.pack([int(i == j) for j in range(128)])
        c = sum((a % 2) << j for j, a in enumerate(v))
        y = _translate(c, 128)
        assert _translate(y, 128) == c
        cols.append(y)
    ranks = [len(_independent(c % (1 << d) for c in cols)[0]) for d in range(129)]
    assert ranks == sorted(ranks)
    assert [ranks[d] for d in (13, 17, 33, 65)] == [13, 16, 17, 33]
    for n, h in ((60, 175), (124, 561)):

        def bounds(radius, n=n):
            for d in (13, 17, 33, 65):
                bits = n * ranks[d]
                repeats = 128 >> (d - 1).bit_length()
                yield Fraction(
                    1001 * _volume(bits, 2 * radius // repeats), 1000 << bits
                )

        limits = list(bounds(h))
        assert max(limits) < Fraction(1, 2**350) <= max(bounds(h + 1))
        print(
            "grid",
            n,
            h,
            [(v.denominator // v.numerator).bit_length() - 1 for v in limits],
        )
    assert {b - a - 4 for a, b in _GROUPS} == {60, 124}
    price = _CAP * len(_GROUPS) * sum(Fraction(1, 2**k) for k in (177, 172, 175))
    assert price + Fraction(1, 2**152) <= Fraction(1, 2**150)
    print("fraction of debit", (price + Fraction(1, 2**152)) * 2**150)


def _reduced():
    p = [(x & 5) | (((x >> 1 ^ x >> 3) & 1) * 0b1010) for x in range(16)]
    for mask in range(16):
        y = _translate(mask, 4)
        d = 4 - ((y & -y).bit_length() - 1) if y else 0
        q = 1 << max(d - 1, 0).bit_length()
        rank = len(_independent(_translate(c, 4) % (1 << d) for c in p)[0])
        values = []
        for x in p:
            v = 0
            for j in range(4):
                if (mask >> j) & 1:
                    v ^= ((x << j) | (x >> (4 - j))) & 15
            assert (v & ((1 << q) - 1)) * (15 // ((1 << q) - 1)) == v
            values.append(v)
        assert len(set(values)) == 1 << rank
        hist = Counter(
            (a ^ b).bit_count() + (b ^ c).bit_count() + (c ^ e).bit_count()
            for a, b, c, e in product(values, repeat=4)
        )
        for h in range(13):
            count = sum(v for k, v in hist.items() if k <= h)
            assert count << (3 * rank) <= 16**4 * _volume(3 * rank, h // (4 // q))
    print("reduced masks and grids", 16**5)


def _radius(n, bits):
    for i, v in enumerate(accumulate(comb(n, j) for j in range(n + 1))):
        if _CAP * v * 2**152 > 1 << bits:
            return i - 1
    return n


def _labels():
    for b in (0, 1, 2, 7, 22, 30):
        print(
            "rank, support, joint, signs",
            b,
            *(_radius(n * b, k * b) for n, k in ((128, 98), (159, 129), (31, 31))),
        )
    assert _CAP * 1001 * 2**152 <= 1000 * 2 ** (129 + 41) < _CAP * 1001 * 2**153
    for shift in range(-256, 257):
        outcomes = []
        for sign in (-1, 1):
            y = shift + 8 * sign
            low = (y + 8) % 16 - 8
            middle = (y + 136) // 16 % 16 - 8
            outcomes.append((low, middle, (low + 16 * middle - shift) % 32 // 8))
        assert outcomes[0][0] == outcomes[1][0] and outcomes[0][1] != outcomes[1][1]
        assert [v[2] for v in outcomes] == [3, 1]


def _taps(x, t, rows, words, step):
    for r in rows:
        k = 128 * (1024 * r + t)
        v = x[k : k + 128]
        if step:
            v = [x[k + step * 128 + i] - c for i, c in enumerate(v)]
        for a, e in enumerate(later(words[r])):
            if e:
                yield e, [-n for n in v[128 - a :]] + list(v[: 128 - a])


def _probe(name, x):
    rng = Random(69)
    words = [rng.getrandbits(129) for _ in range(30)]
    raw = list(_raw(x, words))
    forms = [
        sum(
            (sum(x[128 * (r * 1024 + t) : 128 * (r * 1024 + t + 1)]) % 2) << r
            for r in range(30)
        )
        for t in range(1024)
    ]
    for step in (0, 4):
        pos, rows = _independent(
            (v ^ forms[t + 4] if step else v)
            for t, v in enumerate(forms[: 1024 - step])
        )
        selected = set(rows)
        support, signs = [], []
        errors = []
        mismatches = 0
        for t in pos:
            taps = list(_taps(x, t, rows, words, step))
            other = list(_taps(x, t, set(range(30)) - selected, words, step))
            assert len(taps) == len(rows) * 31 and len(other) + len(taps) == 930
            target = [0] * 128 if step else _digit(10000)
            for i in range(128):
                y = raw[t + step][i] - raw[t][i] if step else raw[t][i]
                mismatches += (y - target[i]) % 2
                fixed = sum(e * v[i] for e, v in other)
                assert y == fixed + sum(e * v[i] for e, v in taps)
                low = (y + 8) % 16 - 8
                plus = fixed + sum(v[i] for _, v in taps)
                assert (plus - low) % 2 == 0
                errors.append((plus - low) % 4 // 2)
                signs.append(sum((v[i] % 2) << j for j, (_, v) in enumerate(taps)))
                form = 0
                for j, r in enumerate(rows):
                    k = 128 * (1024 * r + t)
                    for a in range(128):
                        ix = k + (i - a) % 128
                        val = x[ix] if not step else x[ix + 512] - x[ix]
                        form |= (val % 2) << (128 * j + a)
                support.append(form)
        sign_ids = _independent(signs)[0]
        assert len(sign_ids) == 31 * len(rows)
        assert len(_independent(support)[0]) == 128 * len(rows)
        print(
            name,
            step,
            len(rows),
            mismatches,
            len(support),
            sum(errors[i] for i in sign_ids),
            len(sign_ids),
            flush=True,
        )


if __name__ == "__main__":
    _grid()
    _reduced()
    _labels()
    with TemporaryDirectory() as folder:
        work = Path(folder)
        residual_tape._trace(work)
        _probe("replay", _read(work / "prefix.i8", "b"))
    with TemporaryDirectory() as folder:
        _probe("dense", joint_gate._layout(Path(folder)))
