import json
from fractions import Fraction as F
from itertools import pairwise
from math import comb
from os import environ
from pathlib import Path

from charge import ETA6, J6, N, powers
from event_lists import Local, carried, high, quote, response, t, upper_root

from offers import CHARGES, COUNTS

HERE = Path(environ["SEPARATE"])
T = 2**63
H = 10**4


def band(j):
    if 96 <= j < 112:
        return 4
    if j < 80:
        return 0
    if j < 240:
        return 1
    return 2 if j < 272 else 3


def occurrences():
    full = [0, 0]
    weights = {r: [0, 0] for r in range(68, 109)}
    hits = {r: 0 for r in weights}
    assert tuple(sum(band(j) == i for j in range(512)) for i in range(5)) == COUNTS
    for j in range(512):
        i = band(j)
        op = int(i >= 2)
        p = 171 * (j - 1) % 512
        for w in (p, p + 512):
            full[op] += CHARGES[i]
            times = [(1024 * k + w - 15808) // 128 for k in range(24, 29)]
            assert len(set(times)) == 5
            for r in times:
                weights[r][op] += CHARGES[i]
                hits[r] += 1
    assert min(hits.values()) == 64 and max(hits.values()) == 128
    weak = [2 * max(t[k] for t in weights.values()) for k in range(2)]
    print("two sides, all and exceptional weights", *full, *weak)
    return full, weak


def validate(averages, cap):
    assert len(averages) == len(t.GRIDP) == 481
    assert all(0 <= z <= cap for z in averages)
    major = t.tops(averages, cap)
    assert all(x >= y for (x, _), (y, _) in pairwise(major))
    assert sum(w for _, w in major) == 1
    assert major[0] == (cap, t.LAST)
    for j, p in enumerate(t.GRIDP[:-1]):
        mass = p
        total = 0
        for z, w in major:
            u = min(w, mass)
            total += u * z
            mass -= u
            if mass == 0:
                break
        assert mass == 0 and total >= p * averages[j + 1]
    return major


def profile(late, ordinary):
    test = Local(late, True)
    norms = []
    heights = []
    for p in t.GRIDP:
        raw, _, _ = response(test, p)
        _, y, x = response(Local(4, True), p)
        h, a = high(p, True)
        v = powers(test, p, int(not ordinary))
        if ordinary:
            bound = (
                raw[6]
                + F(6, 1000) * upper_root(raw[6] ** 5, 6)
                + 15 * N * raw[4]
                + 20 * 4300000 * raw[3]
                + 45 * N**2 * raw[2]
                + 18 * 9520 * N**2 * upper_root(raw[2], 2)
                + 9520**2 * 3 * N**2
            )
            assert comb(6, 3) == 20 and v**6 >= bound
        else:
            assert v**6 >= raw[6]
        carry = carried.LOW * (16 * upper_root(y[6], 6) + upper_root(x[6], 6))
        norms.append(t.up(v + ETA6 * a + J6 + carry))
        heights.append(t.up(h))
    levels = list(quote.join(validate(norms, 51000), validate(heights, 1108)))
    assert sum(w for w, _, _ in levels) == 1
    for w, n, h in levels:
        assert (n * H).denominator == (h * H).denominator == (w * T).denominator == 1
    print(
        "late, ordinary, intervals, norm, height",
        late,
        int(ordinary),
        len(levels),
        norms[0],
        heights[0],
    )
    return [[int(w * T), int(n * H), int(h * H)] for w, n, h in levels]


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert (ETA6, J6, N) == (F(248456, 100000), F(290403, 100000), 157353)
    assert 32 * 20 > 6 * 103 and 32 * 25 > 6 * 129 and 3 * (44 - 24) > 47
    full, weak = occurrences()
    tables = [profile(k, v) for k in (5, 4) for v in (True, False)]
    (HERE / "events.json").write_text(json.dumps([full, weak, tables]))


if __name__ == "__main__":
    main()
