from collections import Counter
from fractions import Fraction as F
from math import isqrt

import band_pair
import shift_budget
from polynomial import Q

assert __debug__
_ACTIVE = {0, 4, 6, 7, 8, 9, 12, 14, 15, 16, 17, 18, 23, 29}
_CAP = 6600
_FLAT = 450 * 10**9
_SCALE = 10**5


def _small_slots(big):
    return {16 * b + j for b in big for j in range(16)}


def _marginals():
    assert Q == 2**32 - 99 and all(Q % i for i in range(2, isqrt(Q) + 1))
    for n in (128, 256, 2048):
        assert pow(Q, n // 2, 2 * n) == 1 and pow(Q, n // 4, 2 * n) != 1
    native = set(band_pair._native())
    assert min(native) >= 256
    root = native | set(range(66, 77)) | set(range(32))
    assert root.isdisjoint(range(152, 184))
    seen = _small_slots(root)
    assert {j // 1024 for j in seen if j < 10240} == {0, 1, 4, 6}
    early = _small_slots([*range(12), *range(96, 102)])
    tail = _small_slots(native | set(range(194, 205)))
    unknown = set()
    for b in range(10):
        for r in _ACTIVE:
            block = {1024 * b + j for j in range(1024)}
            if r in {0, 4, 12}:
                continue
            if r in {6, 7, 8, 9, 15}:
                if block & seen:
                    unknown.add((r, b))
                continue
            if r == 14:
                assert not (
                    set(range(1024 * b + 32, 1024 * b + 64)) & _small_slots(native)
                )
                continue
            if r == 29:
                if b < 4:
                    unknown.add((r, b))
                else:
                    assert not (set(range(1024 * b + 64, 1024 * b + 192)) & seen)
                continue
            u = {16: 6, 17: 15, 18: 21, 23: 65}[r]
            row, j = divmod(15808 + 128 * u, 1024)
            assert row == r and j + 128 <= 1024
            pivot = set(range(1024 * b + j, 1024 * b + j + 128))
            if pivot & (tail if u == 65 else early):
                unknown.add((r, b))
    assert len(unknown) == 25
    assert unknown == {(r, b) for r in (6, 7, 8, 9, 15) for b in (0, 1, 4, 6)} | {
        (29, b) for b in range(4)
    } | {(18, 0)}
    return unknown


def _columns(unknown):
    result = []
    for j in range(512):
        fixed = 224 * (80 <= j < 272) + 14336 * (j < 240 and j // 8 in _ACTIVE)
        n = 0
        for k in range(3072 + j, 5712, 512):
            if k < 3312:
                continue
            r, b = divmod((k - 3312) // 8, 10)
            if (r, b) in unknown:
                fixed += 14336
            elif r in _ACTIVE:
                n += 1
        result.append((fixed, n, j >= 80))
    assert sum(n for _, n, _ in result) == 920
    return result


def _expectation(groups):
    counts = shift_budget._counts(32, 96)
    density = F(2**32, Q) ** 128
    den = 16**128
    assert sum(counts) == den
    fail = 920 * density * F(sum(counts[_CAP + 1 :]), den)
    cost = F()
    for (fixed, n, small), count in groups.items():
        v = shift_budget._prices(small)
        base = v[(fixed + n * 4950 + 49) // 50 + 583]
        increment = sum(
            mass * max(0, v[(fixed + n * k + 49) // 50 + 583] - base)
            for k, mass in enumerate(counts)
        )
        cost += count * (base + n * density * F(increment, den))
    assert cost < 391 * 10**9 and fail < F(7, 1000)
    good = 1 - 3 * F(1, Q**256) - cost / _FLAT - fail
    assert good > F(1, 10)
    print("flat mean ceiling", int(cost) + 1, "tail per million", int(10**6 * fail) + 1)
    return good


def _certificate(columns):
    limits = [
        max((fixed + n * _CAP + 49) // 50 for fixed, n, s in columns if s == small)
        for small in (False, True)
    ]
    bounds = []
    reduced = [[], []]
    caps = [(f + n * _CAP + 49) // 50 for f, n, _ in columns]
    for x in range(584, 1168):
        worst = 0
        ratio = 0
        for small, m in enumerate(limits):
            v = shift_budget._prices(bool(small))
            worst = max(worst, v[x + m])
            for j in range(m + 1):
                top = v[1167 - x + j]
                base = v[583 + j]
                assert base > 0 and top <= base
                ratio = max(ratio, (_SCALE * top + base - 1) // base)
        rest = _FLAT * ratio // _SCALE
        bounds.append(5 * worst + rest)
        for costs, start in zip(reduced, (4, 6), strict=True):
            costs.append(
                rest
                + sum(
                    shift_budget._prices(False)[x + caps[j]]
                    for j in range(start, start + 6)
                )
            )
    assert _FLAT % _SCALE == 0 and max(bounds) <= 39 * shift_budget.BAND // 40
    assert limits == [838, 688] and max(bounds) == 497052375330
    assert [max(row) for row in reduced] == [490524940292, 474587030188]
    assert all(max(row) <= 39 * shift_budget.BAND // 40 for row in reduced)
    print("limits", limits, "worst envelope", max(bounds))
    print("omitting both directions", [max(row) for row in reduced])


if __name__ == "__main__":
    band_pair._layout()
    earlier, hit = band_pair._counts()
    columns = _columns(_marginals())
    prob = _expectation(Counter(columns))
    _certificate(columns)
    assert earlier * prob * hit > F(1, 2**99)
    print("enabled passing pair above 2^-99")
