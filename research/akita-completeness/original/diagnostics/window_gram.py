import os
from fractions import Fraction as F
from itertools import product
from math import factorial, isqrt
from pathlib import Path
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory

import band_rows
import residual_tape
from joint_load import _raw
from joint_masks import _GROUPS, _envelope, _rows
from mask_credit import _cap, _layout
from mask_middle import _T, _energy, _planes
from shared import _read

assert __debug__
_DEN = 18816**2
_RATE = 17000 * 10**6


def _ceil(n, d):
    return -(-n // d)


def _root(n):
    return isqrt(n - 1) + 1 if n else 0


def _contrast(x):
    cap = []
    classes = []
    for r in range(30):
        row = x[131072 * r : 131072 * (r + 1)]
        blocks = [[sum(row[128 * a + i :: 512]) for i in range(128)] for a in range(4)]
        total = list(map(sum, zip(*blocks, strict=True)))
        classes.append(
            [[4 * v - t for v, t in zip(block, total, strict=True)] for block in blocks]
        )
    for a in range(4):
        b = [y[a] for y in classes]
        corr = [
            sum(
                sum(
                    p * q
                    for p, q in zip(
                        row, [-z for z in row[128 - d :]] + row[: 128 - d], strict=True
                    )
                )
                for row in b
            )
            for d in range(128)
        ]
        tr = 128 * corr[0]
        L = sum(map(abs, corr))
        cap.append(_ceil(21 * (2 * 170 * 694 * L + 3000 * tr), 80 * 950 * 1024**2))
    return cap


def _observe(raw):
    return [
        [sum(values) for values in zip(*raw[t : t + 4], strict=True)]
        for t in range(len(raw) - 3)
    ]


def _recover(w):
    d = [[0] * len(w[0]) for _ in range(4)]
    for t in range(len(w) - 1):
        d.append([z + y - x for z, y, x in zip(d[t], w[t + 1], w[t], strict=True)])
    return d


def _high(w, d, cap):
    means = [list(map(sum, zip(*d[a::4], strict=True))) for a in range(4)]
    total = list(map(sum, zip(*w[::4], strict=True)))
    z = [
        [1024 * u - 4 * v + b for u, v, b in zip(row, means[t % 4], total, strict=True)]
        for t, row in enumerate(d)
    ]
    h = [0] * 512
    for t in range(512):
        q = _energy(z[t]) + _energy(z[t + 512])
        r = _root(q) + 2048 * _root(cap[t % 4])
        h[(3 * t + 2) % 512] = min(28672, (r**2 // 1024**2 + 448 * 27925) // 42325)
    return h


def _compute(work, d):
    exe = work / "gram"
    run(
        [
            os.environ.get("CXX", "c++"),
            "-std=c++17",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            Path(__file__).with_suffix(".cpp"),
            "-o",
            exe,
        ],
        check=True,
    )
    values = [
        str(d[t + s][i] % 256)
        for a in range(4)
        for i in range(128)
        for t in range(a, 512, 4)
        for s in (0, 512)
    ]
    out = list(
        map(
            int,
            run(
                [exe],
                input=" ".join(values),
                text=True,
                capture_output=True,
                check=True,
            ).stdout.split(),
        )
    )
    assert len(out) == 518
    caps = [0] * 512
    for t in range(512):
        caps[(3 * t + 1) % 512] = out[128 * (t % 4) + t // 4]
    return caps, out[512:]


def _price(g, upper, caps, gram, rate, cost, load):
    total = _DEN * cost * gram
    for j, (off, h, cap) in enumerate(zip(g, upper, caps, strict=True)):
        total += max(
            _envelope(off + (h + m + 49) // 50, j >= 80, rate)
            - _DEN * cost * max(0, m - 9632) ** 2
            for m in (0, *range(1 + (-h) % 50, cap + 1, 50))
        )
    return _ceil(2000 * total + rate * load * _DEN, 2000 * _DEN)


def _window_minor(x):
    p = 257
    powers = [pow(3, i, p) for i in range(128)]
    assert pow(3, 128, p) == p - 1

    def score(r, k):
        return (
            sum(
                a * b
                for t in range(32 * k, 32 * k + 4)
                for a, b in zip(
                    powers,
                    x[(r * 1024 + t) * 128 : (r * 1024 + t + 1) * 128],
                    strict=True,
                )
            )
            % p
        )

    rows = [[score(r, k) for r in range(30)] for k in range(30)]
    det = 1
    for k in range(30):
        i = next(i for i in range(k, 30) if rows[i][k])
        if i != k:
            rows[k], rows[i] = rows[i], rows[k]
            det = -det
        pivot = rows[k][k]
        det = det * pivot % p
        for j in range(k + 1, 30):
            scale = rows[j][k] * pow(pivot, -1, p) % p
            rows[j] = [
                (a - scale * b) % p for a, b in zip(rows[j], rows[k], strict=True)
            ]
    assert det == 218
    print("window determinant", det)


def _replay(work):
    x = _read(work / "prefix.i8", "b")
    rng = Random(69)
    raw = list(_raw(x, [rng.getrandbits(129) for _ in range(30)]))
    e = band_rows._response(work)
    g = [
        (224 * int(80 <= j < 272) + sum(e[j + 3072 : 5712 : 512]) + 49) // 50
        for j in range(512)
    ]
    _window_minor(x)
    mu = _contrast(x)
    w = _observe(raw)
    d = _recover(w)
    h = _high(w, d, mu)
    caps, grams = _compute(work, d)
    assert max(h) <= 1500 and max(caps) <= 22000 and grams[0] <= 5 * 10**9

    def coarse(offsets):
        return _price(
            offsets, [1500] * 512, [22000] * 512, 5 * 10**9, 21 * 10**9, 30, 17590
        )

    assert coarse(g) == 475744838367 < _T
    assert (
        coarse([533] * 512) == 497518740781 < _T < coarse([534] * 512) == 499627915437
    )
    assert mu == [93828, 96118, 93968, 82912]
    assert sum(h) == 349625 and sum(caps) == 10250802
    for a, b in _GROUPS:
        assert all(
            any(x[(1024 * r + a) * 128 : (1024 * r + b) * 128])
            for r, v in _rows(a, b)
            if v < 60
        )
    load, _ = _cap(_layout(), 0)
    assert load == 17590
    assert grams == [
        4906671442,
        5687327074,
        8379117536,
        16760366581,
        37589689503,
        55347529676,
    ]
    for a, bound in enumerate(mu):
        drift = [4 * sum(row[a::4]) - sum(row) for row in zip(*raw, strict=True)]
        assert sum(v * v for v in drift) <= bound * 1024**2
    middle = [0] * 512
    high = [0] * 512
    low = [0] * 512
    for t, line in enumerate(raw):
        lo, m, hi = _planes(line)
        low[3 * t % 512] += _energy(lo)
        middle[(3 * t + 1) % 512] += _energy(m)
        high[(3 * t + 2) % 512] += _energy(hi)
        assert [v - b for v, b in zip(line, raw[t % 4], strict=True)] == d[t]
    assert all(
        m <= c and u <= v for m, c, u, v in zip(middle, caps, high, h, strict=True)
    )
    assert sum(max(0, v - 9632) ** 2 for v in middle) <= min(grams)
    assert 2000 * sum(max(0, v - 9856) ** 2 for v in low) <= load * _DEN
    print("contrast", mu, "total H ceiling", sum(h), "total M ceiling", sum(caps))
    for j, G in enumerate(grams):
        price, cost = min((_price(g, h, caps, G, _RATE, b, load), b) for b in range(33))
        print(32 >> j, "bins", G, cost, price)
        assert (price <= _T) == (j <= 2)
    assert _price(g, h, caps, 0, _RATE, 0, load) == 987706273425
    assert _price(g, h, caps, grams[0], _RATE, 26, load) == 402603879122
    assert _price(g, h, caps, grams[0], _RATE, 26, 28187) == 492678379122


def _small():
    assert all(
        42325 * ((v + 136) // 256) ** 2 <= v * v + 27925 for v in range(-2184, 1912)
    )
    assert sum(F(3**i, factorial(i)) for i in range(16)) > 20
    assert sum(F(694, 1000) ** i / factorial(i) for i in range(10)) > 2
    assert 512 * 511 * (F(1, 2**167) + F(54, 2**169) + F(4, 2**170)) < F(1, 2**145)
    choices = list(product(range(-2, 2), repeat=2))
    counts = [0, 0, 0]
    for first, second in product(choices, repeat=2):
        b = [(a + c) % 16 for a, c in zip(first, second, strict=True)]

        def vector(row, shift):
            return [((v + shift + 10) // 4 % 4 - 2) ** 2 - 1 for v in row]

        basis = [[vector(v, i) for i in range(16)] for v in (first, second, b)]

        def dot(v, u):
            return sum(x * y for x, y in zip(v, u, strict=True))

        G = sum(
            max(dot(x, y) for x in left for y in right)
            for left in basis
            for right in basis
        )
        for s, t in product(range(16), repeat=2):
            vals = [
                x + y + z
                for x, y, z in zip(
                    basis[0][s], basis[1][t], basis[2][(s + t) % 16], strict=True
                )
            ]
            assert dot(vals, vals) <= G
            rank = (
                0
                if first == second == (0, 0)
                else 1
                if first[0] * second[1] == first[1] * second[0]
                else 2
            )
            counts[rank] += 1
    assert sum(counts) == 65536
    print("reduced dependent shifts by integer rank", counts)


if __name__ == "__main__":
    _small()
    with TemporaryDirectory() as folder:
        work = Path(folder)
        residual_tape._trace(work)
        _replay(work)
