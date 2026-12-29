import math
import sys
from itertools import combinations
from pathlib import Path

import numpy as np
from coherent import mu
from coherentstats import charge, residual
from leafplane import D, images
from outerplane import grade
from outerstats import load, primary
from quarticstats import u

assert __debug__
extra = images - primary
counts = np.array([sum(z == j // 8 * 8 for _, z in extra) for j in range(512)])
counts[208:224] *= 2


def collect(runs):
    lines = {}
    n = 0
    for folder in sorted(runs.iterdir()):
        if folder.name.startswith("zero") or not (folder / "L3_n0_input.i8").exists():
            continue
        n += 1
        M, T, E = load(folder, images, counts)[0]
        for r in (1, 0):
            for h in (0, 1):
                for i in range(1, 9 if h else 11):
                    t, g, k = grade(i, h)
                    t = float(t)
                    g = float(g)
                    W = 1 / (1 - np.arange(9) * 2 * t * 21.25 * D / 1e6)
                    z = 1 / np.sqrt(1 + float(mu) * np.mean(W[counts] - 1))
                    B = sum(x * y for x, y in zip(W, M, strict=True)) - E
                    K = z * sum(x * y for x, y in zip(W, T, strict=True))
                    masks = list(combinations(range(6, 12), k))
                    H, b = charge(residual((B, K), r, 20 if r else 23), masks, t, g, k)
                    b = np.maximum(
                        b,
                        [
                            1 + g / (1 - g) * sum(u[4 * j].real ** 2 for j in m)
                            for m in masks
                        ],
                    )
                    cost = np.array([max(H), max(b)] * 2)
                    lines[r, h, i] = np.maximum(lines.get((r, h, i), np.zeros(4)), cost)
    assert n == 63
    for key, v in lines.items():
        print(*key, *[math.ceil(y * 1000) for y in v], flush=True)


if __name__ == "__main__":
    collect(Path(sys.argv[1]))
