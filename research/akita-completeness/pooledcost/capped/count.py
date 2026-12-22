import json
from collections import defaultdict
from pathlib import Path
from time import monotonic

from opposite import (
    GRID,
    INPUTS,
    KEYS,
    LINE,
    SCALE,
    THRESHOLDS,
    Q,
    ceil,
    cv,
    envelope,
    grid,
    intercept,
    parity,
    profiles,
    records,
    up,
)

RANGES = [*range(0, 129, 8)]


def controls(h):
    assert h in RANGES
    pts = []
    for a in INPUTS:
        u = parity(a) * 64
        if h == u:
            pts.append((a, a, 0))
        for b in INPUTS:
            v = parity(b) * 64
            if u < h < v:
                t = 64 * (h - u) // (v - u)
                assert (v - u) * t == 64 * (h - u)
                pts.append((a, b, t))
    return pts


def db(h):
    data = set()
    for a, b, count in controls(h):
        f, g = grid(64 - count, a), grid(count, b)
        v = [x * y for x, y in zip(f, g, strict=True)]
        data.add(
            tuple(
                up(10000 * sum(v[i : i + 4]) + 19 * sum(v[i + 4 : i + 8]), 20000 * GRID)
                for i in range(0, 8 * len(KEYS), 8)
            )
        )
    return sorted(data)


def build():
    initial = monotonic()
    profiles()
    cheap = cv.curves()
    record = records()
    prior = json.loads(Path("opposite.json").read_text())
    upper = {h: db(h) for h in RANGES}
    print("prepared", len(upper), round(monotonic() - initial, 2), flush=True)
    extra = defaultdict(list)
    for lo in RANGES[:-1]:
        for start in [z for z in record if lo - 8 <= z <= lo + 8]:
            for t, prices, terms in record[start]:
                base = intercept(t, prices, terms)
                nonzero = [(i, abs(q)) for i, q in enumerate(terms) if q]
                fees = [
                    max(sum(v * row[i] for i, v in nonzero) for row in upper[h])
                    for h in (lo, lo + 8)
                ]
                extra[lo].append((t, base, prices, fees))
    result = []
    for h in range(129):
        lo = min(h // 8 * 8, 120)
        plain = [r[h] for r in cheap]
        best = dict(prior[h // 8][2])
        for t, v in zip(THRESHOLDS + [64], plain, strict=True):
            best[t] = min(best[t], ceil(v * LINE))
        for t, base, prices, fees in extra[lo]:
            assert min(prices) >= 0
            a, b = fees
            mix = Q((lo + 8 - h) * a + (h - lo) * b, 8 * GRID)
            total = 224 * (base + mix) + sum(
                v * x for v, x in zip(prices, plain[:8], strict=True)
            )
            fee = ceil(total * LINE / SCALE)
            assert fee >= 0
            best[t] = min(best.get(t, fee), fee)
        shape = envelope([(224 * t, x) for t, x in sorted(best.items())])
        print(h, len(shape), best[0], best[49], flush=True)
        result.append([h, h + 1, sorted(best.items())])
    Path("fine.json").write_text(json.dumps(result))


if __name__ == "__main__":
    build()
