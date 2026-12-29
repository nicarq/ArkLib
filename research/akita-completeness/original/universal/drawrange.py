import sys
from collections import Counter
from functools import cache
from itertools import product
from pathlib import Path

from ordinary174 import (
    CAPS,
    FEE,
    FIXED,
    HALF,
    MAX_PLANE,
    RESP,
    ROWS,
    UNIT,
    Q,
    cost,
    score,
    tile,
)
from replayspectral import run

assert __debug__
PAIRS = ((0,), (1, 2), (3,), (4, 5), (10, 11))
EACH = tuple((r,) for r in RESP)


def counts(pairs):
    return (3,) * 8 + (1,) * len(pairs) + (4,) + (3,) * 5


need = counts(PAIRS)
ways = 120**8 * 7**5 * 2**3 * 4**5


def choices(i, pairs=PAIRS):
    r, b = divmod(i, 10)
    if r in RESP:
        return (-1, RESP.index(r), 8 + next(j for j, p in enumerate(pairs) if r in p))
    if 23 <= r <= 28 and b < 4:
        return (-1, 8 + len(pairs) + r - 23)
    return (-1,)


@cache
def transitions(pairs=PAIRS):
    need = counts(pairs)
    assert pairs in (PAIRS, EACH)
    total = ways if pairs == PAIRS else 120**8 * 7**8 * 4**5
    possible = [tuple(range(z, 300, 64)) for z in range(64)]
    remain = Counter(
        c for g in possible for i in g for c in choices(i, pairs) if c >= 0
    )
    states = {(0,) * len(need): 1}
    result = []
    for z, g in enumerate(possible):
        assert 1 <= len(set(g) & FIXED)
        labels = [choices(i, pairs) for i in g]
        remain.subtract(c for line in labels for c in line if c >= 0)
        new = Counter()
        changes = []
        options = list(product(*labels))
        for before, num in states.items():
            for j, mask in enumerate(options):
                after = list(before)
                for item in mask:
                    if item >= 0:
                        after[item] += 1
                if not all(
                    x <= target <= x + remain[t]
                    for t, (x, target) in enumerate(zip(after, need, strict=True))
                ):
                    continue
                aft = tuple(after)
                new[aft] += num
                changes.append((before, aft, j))
        states = new
        result.append((g, options, changes))
    assert states == {need: total}
    return result


def amount(e, g, z, mask, openings):
    n = sum(i in FIXED or 0 <= a < 8 for i, a in zip(g, mask, strict=True))
    assert 1 <= n <= 4
    hidden = sum(a >= 8 for a in mask)
    retained = [i for i, a in zip(g, mask, strict=True) if a < 0 and i not in FIXED]
    caps = ([openings[z]] if z in openings else []) + [HALF] * hidden
    base = [
        sum(e[j:3072:512])
        + 224 * (80 <= j < 272)
        + MAX_PLANE * (j < 240 and z not in openings)
        + sum(e[3312 + 8 * i + j % 8] for i in retained)
        for j in range(8 * z, 8 * z + 8)
    ]
    return tile(cost, n, base, caps)


def extrema(e, overrides=None):
    openings = {r: CAPS for r in ROWS}
    if overrides:
        openings.update(overrides)
    dp = {(0,) * len(need): (0, 0)}
    for k, (group, options, changes) in enumerate(transitions()):
        z = (30 + k) % 64
        prices = [amount(e, group, z, m, openings) for m in options]
        new = {}
        for a, b, j in changes:
            x, y = dp[a]
            i = x + prices[j]
            h = y + prices[j]
            if b in new:
                u, v = new[b]
                i, h = min(u, i), max(v, h)
            new[b] = (i, h)
        dp = new
    return tuple((FEE + Q(k, UNIT)) / 512 for k in dp[need])


def check():
    e = [(k * 331 + 112) % 4400 + 2197 if k < 5712 else 224 for k in range(5904)]
    lo, hi = extrema(e)
    for t in range(10):
        a = {10 * r + (t + r + b) % 10 for r in RESP for b in range(3)}
        b = {10 * r + (t + r + 3) % 10 for pair in PAIRS for r in [pair[t % len(pair)]]}
        c = {
            10 * r + i for r in range(23, 29) for i in range(4) if r == 23 or i != t % 4
        }
        assert lo <= score(e, a, b, c) <= hi
    print("legal assignments", ways, "range", float(lo), float(hi))


def evaluate(paths):
    for path in paths:
        results = {
            p.name: extrema(run(p))
            for p in path.iterdir()
            if (p / "L3_n0_input.i8").exists()
        }
        assert results
        for m in range(2):
            nums = [(values[m], name) for name, values in results.items()]
            print(
                path,
                m,
                len(nums),
                sum(v <= Q(39, 40) for v, _ in nums),
                [(float(v), s) for v, s in (min(nums), max(nums))],
            )


if __name__ == "__main__":
    check()
    evaluate(map(Path, sys.argv[1:]))
