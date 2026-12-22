from pathlib import Path
from math import comb
from functools import cache
from fractions import Fraction as F
from lowprofile import THRESHOLDS
from parity import layers
import json


def generate():
    values = [[[0] * 32 for t in THRESHOLDS] for p in (0, 1)]

    def visit(a, h, r):
        for p in (0, 1):
            for j in range(p, 16, 2):
                v = [r[(x - j) % 16] + r[(-x - j) % 16] for x in range(1, 8)] + [
                    r[(8 - j) % 16]
                ]
                agg = weight = 0
                for k in range(7, -1, -1):
                    agg += v[k] * (k + 1) ** 2
                    weight += v[k]
                    values[p][k][h] = max(values[p][k][h], agg - k * k * weight)
        if h < 31:
            for x in range(a, 8, 2):
                visit(x, h + 1, [r[(i + x) % 16] + r[(i - x) % 16] for i in range(16)])

    visit(1, 0, [1] + [0] * 15)
    return values


def check_curves(v):
    old = json.load(open("odd.json"))
    assert [[max(a, b) for a, b in zip(r, s)] for r, s in zip(*v)] == old


@cache
def layer(n, h):
    table = json.loads(Path(__file__).with_name("parity_odd.json").read_text())
    return [
        [
            [
                [
                    sum(
                        comb(u, j) * comb(n - u, h - j) * row[j + f] * 2 ** (31 - j - f)
                        for j in range(h + 1)
                    )
                    for u in range(n + 1)
                ]
                for f in range(32 - h)
            ]
            for row in block
        ]
        for block in table
    ]


def curve(n, h, t, H):
    d0 = max(0, H - n)
    d1 = min(H, 128 - n)
    md = F(min((2 * (128 - n) - (128 - n) // 4) * H, 224 * d1), 224)
    assert md >= d0
    pay = []
    slope = F(0)
    for p in (0, 1):
        values = layer(n, h)[p][t]

        def val(d):
            return max(
                values[f][H - d]
                for f in range(max(0, d - (128 - n - 31 + h)), min(d, 31 - h) + 1)
            )

        base = val(d0)
        pay.append(base)
        for d in range(d0 + 1, d1 + 1):
            slope = max(slope, F(val(d) - base, d - d0))
    return pay, slope * (md - d0)


def cost(H, t):
    parts = list(layers())[:4]
    tab = [curve(n, h, t, H) for n, h in parts]
    floor = max(sum(row[p] for row, charge in tab) for p in (0, 1))
    loss = sum(charge for row, charge in tab)
    other = 2**98 - sum(comb(n, h) for n, h in parts)
    return 224 * F(floor + loss + other * 2**31 * (64 - THRESHOLDS[t]), 2**129)


def curves():
    return [[cost(H, t) for H in range(129)] for t in range(9)]


if __name__ == "__main__":
    data = generate()
    check_curves(data)
    json.dump(data, open("parity_odd.json", "w"))
