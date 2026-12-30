from collections import Counter
from itertools import pairwise, product
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

import affine_profile
import band_rows
import residual_tape
from joint_load import _raw
from shared import _read
from shift_budget import BAND, _prices

assert __debug__
_W = [1, 2, 2, 2] * 32
_T = 39 * BAND // 40
_RATES = (8, 10, 12, 14, 20)


def _energy(z):
    return sum(w * x * x for w, x in zip(_W, z, strict=True))


def _planes(z):
    def letter(x):
        return (x + 8) % 16 - 8

    lo = [letter(x) for x in z]
    mid = [letter((x + 8) // 16) for x in z]
    high = [(x + 136) // 256 for x in z]
    assert min(z) >= -2184 and max(z) <= 1911
    assert all(
        x == l + 16 * m + 256 * h and -8 <= h <= 7
        for x, l, m, h in zip(z, lo, mid, high, strict=True)
    )
    return lo, mid, high


def _candidate(z, y, rate, reverse):
    l, m, h = _planes(z)
    r, n, k = _planes(y)
    a = [u + 256 * v for u, v in zip(l, h, strict=True)]
    b = [u + 256 * v for u, v in zip(r, k, strict=True)]
    s = [u + v for u, v in zip(m, n, strict=True)]
    d = [max(-8, t - 7) for t in s]
    e = [t - u for t, u in zip(s, d, strict=True)]
    for i in range(128):
        if (abs(d[i]) < abs(e[i])) != reverse:
            d[i], e[i] = e[i], d[i]

    def letter_cost(v, offset, mid):
        return (offset + 16 * mid) ** 2 - v**2

    def cost(z, offset, row):
        return [letter_cost(*t) for t in zip(z, offset, row, strict=True)]

    x0, x1 = cost(z, a, d), cost(z, a, e)
    y0, y1 = cost(y, b, e), cost(y, b, d)
    x = sum(i * j for i, j in zip(x0, _W, strict=True))
    u = sum(i * j for i, j in zip(y0, _W, strict=True))
    items = []
    for i in range(128):
        p, q = x0[i] - x1[i], y0[i] - y1[i]
        if x <= 0:
            p, q = q, p
        if p > 0:
            gain = 10 * p + rate * q
            items.append((-(gain * 10**6 // max(1, abs(d[i] ** 2 - e[i] ** 2))), i))
    for _, i in sorted(items):
        if x <= 0 and u <= 0:
            break
        x += _W[i] * (x1[i] - x0[i])
        u += _W[i] * (y1[i] - y0[i])
        d[i], e[i] = e[i], d[i]
    if x > 0 or u > 0:
        return z, y
    return [i + 16 * j for i, j in zip(a, d, strict=True)], [
        i + 16 * j for i, j in zip(b, e, strict=True)
    ]


def _base(raw):
    base = [0] * 512
    for t, z in enumerate(raw):
        l, _, h = _planes(z)
        base[3 * t % 512] += _energy(l)
        base[(3 * t + 2) % 512] += _energy(h)
    return base


def _measure(raw, g, opening, label):
    r = _base(raw)
    for t, z in enumerate(raw):
        r[(3 * t + 1) % 512] += _energy(_planes(z)[1])
    profile = Counter(
        (5 - int(80 <= j < 240), j >= 80, (r[j] + opening[j] + 49) // 50)
        for j in range(512)
    )
    p = affine_profile._bound(0, 1, False, 1, profile)
    result = band_rows._bounds(label, g, r)
    print("primary lower bound", p)
    return result, p


def _fee(base, g, j, m):
    v = _prices(j >= 80)
    return v[min(len(v) - 1, g[j] + (base[j] + m + 49) // 50)]


def _replace(raw, g):
    base = _base(raw)
    out = raw.copy()
    for t in range(0, 512, 2):

        def option(rate, reverse, t=t):
            row = [
                v
                for s in (t, t + 512)
                for v in _candidate(raw[s], raw[s + 1], rate, reverse)
            ]
            value = sum(
                _fee(
                    base,
                    g,
                    (3 * (t + k) + 1) % 512,
                    _energy(_planes(row[k])[1]) + _energy(_planes(row[k + 2])[1]),
                )
                for k in (0, 1)
            )
            return value, row

        _, (out[t], out[t + 1], out[t + 512], out[t + 513]) = max(
            (option(rate, r) for r in (False, True) for rate in _RATES),
            key=lambda x: x[0],
        )
    for a, b in zip(raw, out, strict=True):
        assert _planes(a)[::2] == _planes(b)[::2] and _energy(b) <= _energy(a)
    for t in range(0, 1024, 2):
        for a, b, c, d in zip(raw[t], raw[t + 1], out[t], out[t + 1], strict=True):
            assert a + b == c + d
        assert _energy(
            [a - b for a, b in zip(out[t], out[t + 1], strict=True)]
        ) <= _energy([a - b for a, b in zip(raw[t], raw[t + 1], strict=True)])
    assert sum(_energy(y) < _energy(x) for x, y in zip(raw, out, strict=True)) == 1008
    return out


def _ranges(sums):
    c = [0]
    for t in sums:
        c.append(t - c[-1])
    lo = max(-8 - x if i % 2 == 0 else x - 7 for i, x in enumerate(c))
    hi = min(7 - x if i % 2 == 0 else x + 8 for i, x in enumerate(c))
    assert lo <= hi
    return [
        [(x + (-p if i % 2 else p)) ** 2 for p in (lo, hi)] for i, x in enumerate(c)
    ]


def _exhaustive():
    for n in (2, 4):
        for row in product(range(-8, 8), repeat=n):
            pairs = [a + b for a, b in pairwise(row)]
            ends = _ranges(pairs)
            if n == 4:
                x, y, z, u = row
                for k in (1, 2, 4, 8, 16, 32):
                    for residue in (False, True):
                        points = _linked(x + y, z + u, y + z, k, residue)
                        assert all(
                            min(pair) <= r <= max(pair)
                            for pair, r in zip(points, row, strict=True)
                        )
                        if k == 32:
                            assert all(
                                sorted(a) == sorted(t * t for t in b)
                                for a, b in zip(ends, points, strict=True)
                            )
            for j in range(0, n, 2):
                a, b = ends[j : j + 2]
                assert row[j] ** 2 <= max(a) and row[j + 1] ** 2 <= max(b)
                assert row[j] ** 2 + row[j + 1] ** 2 <= max(a[0] + b[0], a[1] + b[1])
        print("checked digit strings", 16**n)


def _middle_range(s):
    return max(-8, s - 7), min(7, s + 8)


def _linked(s, t, b, levels, residue):
    yl, yu = _middle_range(s)
    zl, zu = _middle_range(t)
    if residue:
        a = yl + zl + (b - yl - zl) % levels
        c = yu + zu - (yu + zu - b) % levels
    else:
        step = 32 // levels
        a = (b + 16) // step * step - 16
        c = a + step - 1
    assert a <= b <= c
    y0, y1 = max(yl, a - zu), min(yu, c - zl)
    z0, z1 = max(zl, a - yu), min(zu, c - yl)
    assert y0 <= y1 and z0 <= z1
    return ((s - y0, s - y1), (y0, y1), (z0, z1), (t - z0, t - z1))


def _prices_by_group(raw, g, levels, residue=False):
    base = _base(raw)
    terms = [[0, 0, 0] for _ in range(256)]
    for t in range(0, 1024, 4):
        mid = [_planes(z)[1] for z in raw[t : t + 4]]
        for i, w in enumerate(_W):
            x, y, z, u = (m[i] for m in mid)
            bounds = _linked(x + y, z + u, y + z, levels, residue)
            for j in (0, 2):
                (a, b), (c, d) = bounds[j : j + 2]
                v = terms[(t + j) % 512 // 2]
                v[0] += w * max(a * a, b * b)
                v[1] += w * max(c * c, d * d)
                v[2] += w * max(a * a + c * c, b * b + d * d)
    out = []
    for p, (a, b, c) in enumerate(terms):
        i, j = (6 * p + 1) % 512, (6 * p + 4) % 512
        assert a <= c and b <= c
        first = 1 + (-base[i]) % 50
        out.append(
            max(
                _fee(base, g, i, x) + _fee(base, g, j, min(b, c - x))
                for x in (0, *range(first, a + 1, 50))
            )
        )
    return [x + y for x, y in zip(out[::2], out[1::2], strict=True)]


def _replay(work):
    residual_tape._trace(work)
    rng = Random(69)
    raw = list(
        _raw(_read(work / "prefix.i8", "b"), [rng.getrandbits(129) for _ in range(30)])
    )
    e = band_rows._response(work)
    opening = [
        224 * int(80 <= j < 272) + sum(e[j + 3072 : 3312 : 512]) for j in range(512)
    ]
    g = [
        (224 * int(80 <= j < 272) + sum(e[j + 3072 : 5712 : 512]) + 49) // 50
        for j in range(512)
    ]
    out = _replace(raw, g)
    assert _measure(raw, g, opening, "stock") == (
        (75208853047, 0, 0, 0),
        (120830564923, 44),
    )
    assert _measure(out, g, opening, "relaxed") == (
        (509391923255, 64364, 59473, 59473),
        (680833008568, 112),
    )
    assert 75208853047 < _T < 509391923255 and 680833008568 > BAND
    p = _prices_by_group(raw, g, 1)
    q = _prices_by_group(raw, g, 32)
    assert _prices_by_group(out, g, 1) == p
    for levels, interval, residue in (
        (2, 644485467131, 743811536357),
        (4, 537774175709, 731383497080),
        (8, 437054502299, 669542690792),
        (16, 374468514071, 425399458880),
    ):
        assert sum(_prices_by_group(raw, g, levels)) == interval
        assert sum(_prices_by_group(raw, g, levels, True)) == residue
        print("levels", levels, interval, residue)
    assert sum(p) == 746138311639 and sum(q) == 341909740638
    gain = sorted((x - y for x, y in zip(p, q, strict=True)), reverse=True)
    assert min(gain) >= 0
    k = next(i for i in range(129) if sum(p) - sum(gain[:i]) <= _T)
    print("links", k, sum(p) - sum(gain[: k - 1]), sum(p) - sum(gain[:k]))
    assert k == 70
    assert (
        sum(p) - sum(gain[: k - 1]) == 500069359691
        and sum(p) - sum(gain[:k]) == 497201425502
    )
    fixed = next(i for i in range(129) if sum(q[:i]) + sum(p[i:]) <= _T)
    assert fixed == 78
    print("first", fixed, sum(q[:fixed]) + sum(p[fixed:]))


if __name__ == "__main__":
    _exhaustive()
    with TemporaryDirectory() as path:
        _replay(Path(path))
