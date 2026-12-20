from collections import Counter, defaultdict
from functools import cache
from os import environ
from pathlib import Path
from sys import path

SRC = Path(environ.get("SRC", Path(__file__).resolve().parent.parent)).resolve()
path.insert(0, str(SRC / "sparsecost"))

from sparse_layout import band, high, removed

WIDTHS = (53, 88)


@cache
def placements(width):
    starts = defaultdict(list)
    for i in range(2560):
        end = min(i + width, 2560)
        rows = tuple(range(6 * i // 256, (6 * end - 1) // 256 + 1))
        assert len(rows) <= 4 and len({r % 4 for r in rows}) == len(rows)
        starts[rows].append(i)
    return starts


def height(width, e0):
    return 45 + 5 * int(e0) + (6 * width + 255) // 256


def layout(rows, e0):
    live = {(15808 + 128 * r + offset) // 1024 for r in rows for offset in (0, 127)}
    zero = set(range(16, 22 + int(not e0))) - live
    if max(rows) < 32 and not e0:
        zero.add(13)
    if min(rows) >= 32:
        zero.add(12)
    counts = removed(zero)
    shape = Counter()
    for j in range(512):
        i = band(j)
        k = (4 if i == 1 else 5) - counts[j]
        assert k > 0
        if j >= 240:
            state = "none"
        elif j // 8 in zero:
            state = "empty"
        elif j // 8 in (12, 13):
            state = "weak"
        else:
            state = "normal"
        v = 171 * (j - 2) % 512
        shape[i, k, j < 32, state, high(v, e0, rows)] += 1
    return tuple(sorted(zero)), shape


@cache
def layouts(width, e0):
    return [(*layout(rows, e0), starts) for rows, starts in placements(width).items()]
