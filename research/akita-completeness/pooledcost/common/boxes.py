import json
from dataclasses import replace
from fractions import Fraction as F
from math import ceil

from baseline import PRICE
from local_cost import M, S, env, from_capture, guide, quote, rates

levels, _, _ = json.loads(PRICE.read_text())
assert 16000 == 125 * 2 * 64 and 9632 == 75 * 2 * 64 + 2 * 16
assert 125 <= 2 * 96
for n in (6, 17, 56):
    rows = from_capture(n, 0)
    example = tuple(
        replace(r, y=32000 if i == 272 else 19264, rad=17 * env.root_upper(28672))
        for i, r in enumerate(rows)
    )
    actual, budget = quote(example, "inverse")
    j = example[272]
    V = sum(x.weight for x in rows)
    assert j.band == 3 and j.y == 32000
    x = j.image // 5
    assert x < 5500
    l = 8 * (x // 8)
    e = (5 * (l + 8) - 1 + 49) // 50
    v = (j.y + 49) // 50
    assert 50 * v - 49 <= j.y and v == 640
    assert 5 * (rates[3][l] - 1) <= j.weight
    full = guide[e + v]
    price = levels[(j.image + j.y + 49) // 50]
    assert full >= price
    lo = min(F(M * (5 * price - 3 * j.weight), 5 * V), M * (F(S, V) - F(3, 5)))
    assert actual < 1480 < lo
    print(
        n,
        "arbitrary energy array, V image W actual level, old lower ppm, new upper milli-ppm",
        V,
        j.image,
        j.weight,
        price,
        int(lo),
        ceil(1000 * actual),
    )
