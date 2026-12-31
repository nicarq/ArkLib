import sys
from fractions import Fraction as Q
from itertools import product
from math import ceil, comb, prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import j
from e import CYL, MASS, P, exp_up, up

assert __debug__


def _extremes(n):
    return sorted((abs(4 * n - 8 * i) for i in range(n)), reverse=True)


def _small():
    for n in (4, 6, 8):
        cases = list(product((-4, 4), repeat=n))
        for a in range(1, 2 * n, 2):
            if n == 6 and a % 3 == 0:
                continue
            for shift in range(2 * n):
                signs = [1 if (a * i + shift) % (2 * n) < n else -1 for i in range(n)]
                for x in cases:
                    taps = [abs(sum(signs[i] * (x[i-t] if i >= t else -x[i-t]) for i in range(n)))
                            for t in range(n)]
                    assert all(b <= m for b, m in zip(sorted(taps, reverse=True), _extremes(n), strict=True))


def _moment(t):
    c = [up(exp_up(t * v) + exp_up(-t * v), 2) for v in _extremes(128)]
    coeffs = [1] + [0] * 31
    total = 0
    for i, value in enumerate(c, 1):
        for k in range(31, 0, -1):
            coeffs[k] += value * coeffs[k - 1]
        for n, k, fixed, _ in CYL:
            if n == i:
                total += coeffs[k] * prod(c[j] for j in fixed)
    return Q(total, MASS * P**31)


def _reached():
    for threshold, tilt, bits in ((1912, 823, 118), (2048, 884, 139), (2184, 946, 162)):
        t = Q(tilt, 10**6)
        per_projection = Q(exp_up(-threshold * t), P)**128 * _moment(t)**110
        reached = per_projection / (1 - Q(15, 10**10))
        assert reached * 2**26 < Q(1, 2**bits)
        if threshold == 2184:
            assert reached < Q(1, 2**188)
        print("L1 projection", threshold, "union below 2^-", bits)


def _level(row, column):
    return (64 * row + column // 16) % 3


def _eligible(column):
    return {r for r in range(29) if r >= 12 or _level(r, column) != 2}


def _odd(column):
    return 0 if _level(0, column) != 2 else 1


def _pivots():
    choices = [c for c in range(192) if c % 16 < 14 and _odd(c) == 0]
    pivots = [choices.pop(0)]
    for r in range(30):
        c = next(c for c in choices if r >= 12 or r in _eligible(c))
        choices.remove(c)
        pivots.append(c)
        assert _odd(c) == 0
        delta = [b-a for a, b in zip(j._cell(r == 0, None), j._cell(r == 0, 0), strict=True)]
        assert delta.count(0) == 127 and delta.count(-16) == 1
    return pivots


def _mild():
    pivots = _pivots()
    assert len(set(pivots)) == 31
    columns = [c for c in range(1024) if c % 16 < 14 and c not in pivots]
    types = set()
    for c in range(1024):
        assert _odd(c) in _eligible(c)
        if c in columns:
            types.add((tuple(sorted(_eligible(c))), _odd(c)))
    assert len(columns) == 865 and len(types) == 3 and all(len(a) == 25 for a, _ in types)
    support = sum(Q(comb(48, h) * comb(80, 31-h), 4**h) for h in range(32))
    few = 128 * len(types) * 4**117 * (support / MASS)**25
    assert few < Q(1, 2**148)
    t = Q(29, 30)
    for offset in range(16):
        value = sum(comb(117, h) * t**(((h + offset) % 16 - 8)**2) for h in range(118))
        assert value / 2**117 < Q(622, 1000)
    small = Q(622, 1000)**len(columns) / t**ceil(Q(4000 * 512, 224))
    assert small < Q(1, 2**145)
    fail = Q(47198061, 10**10)
    loss = (few + small + Q(1, 2**154)) / (1 - fail) + fail**4096
    assert loss < Q(1, 2**145)
    assert 977000000 + 170000 * (28672 + 4000 + 22000 - 54500) == 1006240000
    print("pivots", *pivots)
    print("price >= 1.00624 with L1 high zero except on mean mass below 2^-145")


if __name__ == "__main__":
    _small()
    _reached()
    j._layout()
    j._images()
    j._prices()
    _mild()
