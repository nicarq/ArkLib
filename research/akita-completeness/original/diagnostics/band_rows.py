from pathlib import Path
from tempfile import TemporaryDirectory

import band_pair
import dense
import joint_masks
import physical
import residual_tape
import shift_budget
import shift_replay
from shared import _read

assert __debug__
_T = 39 * shift_budget.BAND // 40
_CENTER = _T // 512
_ANCHORS = (*range(584, 589), *range(1163, 1168))
_ADJUST = {589: 40, 590: 10, 1158: 35, 1159: 74, 1160: 113, 1161: 143, 1162: 175}


def _interpolation():
    assert _CENTER * 512 == _T
    prices = []
    for small, limit in enumerate([1697, 1698]):
        v = shift_budget._prices(bool(small))
        assert v[1167 + limit] <= _T < v[1168 + limit]
        for z in range(limit + 1):
            for omit in (False, True):
                a = v[z + (584 if omit else 583)] - _CENTER
                b = v[z + (1167 if omit else 0)] - _CENTER
                assert a != 0
                prices.append((a, b, v, z, omit))
    denominator = 58300
    for x in range(589, 1163):
        beta = 100 * (x - 584) + _ADJUST.get(x, 0)
        assert beta >= 0
        lo, hi = 0, denominator
        for a, b, v, z, omit in prices:
            need = denominator * (v[z + (x if omit else 1167 - x)] - _CENTER) - beta * b
            if a > 0:
                lo = max(lo, (need + a - 1) // a)
            else:
                hi = min(hi, need // a)
        assert lo <= hi, x
    print(
        "verified",
        len(prices) * 574,
        "centered price comparisons",
        len(_ANCHORS),
        "anchors",
    )


def _response(work):
    y = _read(work / "third.i8", "b")
    assert len(y) == 5904 * 128
    return [sum(v * v for v in y[k : k + 128]) for k in range(0, len(y), 128)]


def _measured(work, name, e):
    joint_masks._trace(name, _read(work / "prefix.i8", "b"), e)
    js = range(512)
    base = [
        (224 * (80 <= j < 272) + sum(e[3072 + j : 5712 : 512]) + 49) // 50 for j in js
    ]
    r = [sum(e[j:3072:512]) for j in js]
    return _bounds(name, base, r)


def _bounds(name, base, r):
    js = range(512)
    tables = [shift_budget._prices(j >= 80) for j in js]

    def price(j, x):
        v = tables[j]
        return v[min(len(v) - 1, base[j] + x)]

    actual = sum(price(j, (r[j] + 49) // 50) for j in js)

    def capacity(x):
        low = [price(j, min(x, 1167 - x)) for j in js]
        return _T - sum(low), [price(j, x) - low[j] for j in js]

    anchors = [capacity(x) for x in _ANCHORS]
    assert all(max(delta) <= cap for cap, delta in anchors)
    rows = []
    complete = lower = upper = 0
    for i in js:
        hits = [j for j in js if j != i and r[i] + r[j] >= 58302]
        complete += len(hits)
        required = set()
        maximum = int(len(hits) == 511)
        for cap, delta in reversed(anchors):
            order = sorted(hits, key=delta.__getitem__, reverse=True)
            deficit = sum(delta[j] for j in hits) + delta[i] - cap
            need = deficit
            k = 0
            while need > 0:
                need -= delta[order[k]]
                k += 1
            maximum = max(maximum, k)
            if sum(delta[j] for j in required) < deficit:
                required.update(order[:k])
        if len(hits) == 511 and not required:
            required.add(hits[0])
        lower += maximum
        upper += len(required)
        rows.append([i] + [j for j in hits if j not in required])
    assert lower <= upper <= complete
    for x in range(1168):
        cap, delta = capacity(x)
        if x <= 583:
            assert cap >= 0 and max(delta) == 0
        else:
            assert all(sum(delta[j] for j in row) <= cap for row in rows)
    assert all(1 <= len(row) < 512 for row in rows)
    print(name, actual, complete, lower, upper, flush=True)
    return actual, complete, lower, upper


def _replay(work):
    assert _measured(work, "pair", band_pair._replay(work)) == (2442494287, 2, 0, 0)
    residual_tape._trace(work)
    assert _measured(work, "zero", _response(work)) == (74456903317, 0, 0, 0)
    physical.build(physical.HERE.parent, work, Path(dense.__file__).with_suffix(".cpp"))
    dense.replay(work, *dense.fixture())
    assert _measured(work, "dense", _response(work)) == (
        290099463690,
        245708,
        108335,
        108335,
    )
    shift_replay._trace(work, *shift_replay._fixture())
    assert _measured(work, "shift", _response(work)) == (170127810, 0, 0, 0)


def _early_constraint():
    z = [506 + (j < 237) for j in range(512)]
    r = [29150 + (j < 3) for j in range(512)]
    assert _bounds("arithmetic", z, r) == (499213585299, 6, 6, 6)
    endpoint = sum(
        shift_budget._prices(j >= 80)[z[j] + 1167 * (j < 3)] for j in range(512)
    )
    assert endpoint == 89000093324 < _T


if __name__ == "__main__":
    _interpolation()
    _early_constraint()
    with TemporaryDirectory() as folder:
        _replay(Path(folder))
