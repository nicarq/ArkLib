from image_plane import *
from collections import Counter
from math import ceil
from pathlib import Path
from hashlib import sha256
import os, json

Q = 2**32 - 99
SEL = F(1000421, 10**6)
S = 512 * 10**9
M = 509958579976
GAP = S - F(3, 5) * M
H = F(3, 5) / GAP
P = F(200, 199) * F(37, 25000) * M / GAP
C = F(200, 199) * F(37, 25000) * S * F(5, 3) / GAP
A = P - 3 * C / 16
W = F(20567920217, 46095619198)
known = F(1736226, 10**9)
slack = (known - W * A) / (2 * C)
assert slack < F(495, 10000)


def layout():
    whole = [
        3,
        2,
        2,
        3,
        2,
        2,
        0,
        0,
        0,
        0,
        2,
        2,
        10,
        10,
        0,
        0,
        10,
        10,
        10,
        10,
        10,
        10,
        10,
        4,
        4,
        4,
        4,
        4,
        4,
        0,
    ]
    bands = json.loads(Path(os.environ["TARIFF"]).read_text())[2]
    assert bands == [0] * 80 + [1] * 160 + [2] * 32 + [3] * 240
    options = []
    for b in range(30):
        if 23 <= b <= 28:
            continue
        number = 10 - whole[b] - int(b in [0, 1, 2, 3, 4, 5, 10, 11])
        rows = []
        for a in range(10):
            row = {bands[(3312 + 80 * b + 8 * a + k) % 512] for k in range(8)}
            (i,) = row
            rows.append(i)
        for j in range(number):
            options.append(tuple(sorted(set(sorted(rows)[j : j + 11 - number]))))
    assert len(options) == 124
    return Counter(options)


LAYOUT = layout()


def grid(g, t):
    fresh = [0] * (len(g) + 64 * t)
    for z, m in Counter(t * x * x for x in range(-8, 8)).items():
        for i, n in enumerate(g):
            fresh[i + z] += m * n
    return fresh


def rank():
    vals = [[max(pi(b, x - 4816), 0) for x in range(14337)] for b in range(4)]
    for t in vals:
        assert t[: t.index(0) + 1] == sorted(t[: t.index(0) + 1], reverse=True)
        assert t[t.index(0) :] == sorted(t[t.index(0) :])
    g = [1]
    for j in range(32):
        g = grid(g, 1)
    for i in range(97):
        d = 96 - i
        if d < 18:
            assert sum(g) == 16 ** (128 - d)
            costs = [
                ceil(
                    SEL
                    * F(2**32, Q) ** (128 - d)
                    * 8
                    * F(
                        sum(n * max(t[j], t[j + 128 * d]) for j, n in enumerate(g)),
                        sum(g) * den,
                    )
                )
                for t in vals
            ]
            raw = sum(n * max(costs[j] for j in group) for group, n in LAYOUT.items())
            cap = 1 + 5 * (slack + H * raw)
            print("affine", 128 - d, costs, raw, ceil(cap * 10**9), flush=True)
        if i != 96:
            g = grid(g, 2)


if __name__ == "__main__":
    print("weight classes", LAYOUT)
    rank()
