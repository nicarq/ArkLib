from collections import Counter
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

import band_rows
import joint_gate
import physical
from joint_load import _raw
from mask_middle import _T, _energy, _fee, _planes
from shift_budget import _prices
from window_gram import _observe, _recover

assert __debug__


def _anchors(x):
    anchors = {}
    clean = []
    counts = Counter()
    for t in range(1024):
        cells = [x[i : i + 128] for i in range(128 * t, len(x), 128 * 1024)]
        if all(not any(y) for y in cells):
            anchors[t % 4] = t
            counts[t % 4] += 1
        if all(
            all(v == (-8 if r == 25 else 0) for v in y) for r, y in enumerate(cells)
        ):
            clean.append(t)
    return anchors, clean, counts


def _anchored(w, anchors):
    if len(anchors) < 3:
        return None
    d = _recover(w)
    offsets = {a: [-v for v in d[t]] for a, t in anchors.items()}
    if len(anchors) == 3:
        a = next(i for i in range(4) if i not in offsets)
        offsets[a] = [
            b - sum(row[i] for row in offsets.values()) for i, b in enumerate(w[0])
        ]
    return [
        [v + s for v, s in zip(row, offsets[t % 4], strict=True)]
        for t, row in enumerate(d)
    ]


def _floor(clean):
    m = [0] * 512
    for t in clean:
        m[(3 * t + 1) % 512] += 14336
    assert Counter(m) == {28672: 240, 14336: 121, 0: 151}

    def lower(j, mid):
        n = 5 - int(80 <= j < 240)
        index = (4817 * n + 49) // 50 + (mid + 49) // 50 + (9856 + 49) // 50
        return _prices(j >= 80)[index]

    return sum(lower(j, v) for j, v in enumerate(m))


def _replay(work):
    x = joint_gate._layout(work)
    anchors, clean, counts = _anchors(x)
    assert counts == {0: 18, 1: 28, 2: 4, 3: 4} and len(clean) == 601
    assert _floor(clean) == 779326492255 > _T
    e = band_rows._response(work)
    g = [
        (224 * int(80 <= j < 272) + sum(e[j + 3072 : 5712 : 512]) + 49) // 50
        for j in range(512)
    ]
    rng = Random(69)
    words = [rng.getrandbits(129) for _ in range(30)]
    words[25] = physical.word_from_support(
        list(range(31)), sum(1 << i for i in range(1, 31, 2))
    )
    raw = list(_raw(x, words))
    w = _observe(raw)
    for drop in range(4):
        assert _anchored(w, {a: t for a, t in anchors.items() if a != drop}) == raw
    recovered = _anchored(w, anchors)
    assert recovered == raw
    r = [0] * 512
    for t, y in enumerate(recovered):
        for b, plane in enumerate(_planes(y)):
            r[(3 * t + b) % 512] += _energy(plane)
    price = sum(_fee([0] * 512, g, j, v) for j, v in enumerate(r))
    assert price == 200914404863 < _T and max(r) == 28914 and 2 * max(r) < 58302
    print("unconstrained floor", _floor(clean), "anchored", price, "max energy", max(r))


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        _replay(Path(folder))
