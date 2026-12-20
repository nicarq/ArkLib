from collections import defaultdict
from fractions import Fraction
from itertools import product

from rankone import (
    ALL,
    ENDS,
    INTERIORS,
    ROWS,
    layout,
    pack,
    profiles,
    target,
    witnesses,
)


def linear_slots(rows, block):
    slots = defaultdict(lambda: defaultdict(set))
    for row, column in product(ROWS, range(256)):
        absolute = (8 * block + row - 124) * 256 + column
        if absolute >= 16768:
            slots[(absolute - 16768) // 11][row].add(column)
    return [dict(part) for part in slots.values() if part.keys() <= rows]


def bands(rows, band):
    return {64 * band + j for j in range(64) if (j + 4) // 8 in rows}


def brute(
    rows, block, band, o, stage, caps, selected, anchor, later, stationary=frozenset()
):
    pieces = [item for item in linear_slots(rows, block) if item.keys() & selected]
    K = bands(rows, band)
    short = [a for a in pieces if len(a) > 1 or sum(map(len, a.values())) < 11]
    fees = [[] for _ in ROWS]
    for part in pieces:
        if len(part) == 1:
            i, q = next(iter(part.items()))
            if len(q) == 11:
                fees[i].append(len(q - K))
    costs = []
    for values in fees:
        cumulative = [0]
        for v in sorted(values):
            cumulative.append(v + cumulative[-1])
        costs.append(cumulative)
    assert len(short) <= 10
    answer = 0
    for subset in range(1 << len(short)):
        used = [0] * 9
        outer = [0] * 9
        after = [0] * 9
        for index, part in enumerate(short):
            if subset >> index & 1:
                step = min(stage[i] for i in part)
                for i, sites in part.items():
                    if step == stage[i]:
                        used[i] += len(sites)
                    outer[i] += len(sites - K)
                    if anchor not in part:
                        after[i] += len(sites - K)
        score = subset.bit_count()
        for i in ROWS:
            limit = min(o, later - 1) if i in stationary else o
            if used[i] > caps[i] or outer[i] > limit:
                break
            if anchor is not None and after[i] > later:
                break
            for k in range(1, len(costs[i])):
                if used[i] + 11 * k > caps[i] or outer[i] + costs[i][k] > limit:
                    break
                if (
                    anchor is not None
                    and i != anchor
                    and after[i] + costs[i][k] > later
                ):
                    break
                score += 1
        else:
            answer = max(answer, score)
    return answer


def addresses():
    counts = []
    for block in range(23, 29):
        base = linear_slots(ALL, block)
        assert base == list(witnesses(ALL, block))
        cuts = [11 - sum(map(len, cell.values())) for cell in base]
        assert max(cuts) <= 10
        assert sum(cuts) == (6 if block < 27 else 17)
        assert all(not m or cell.keys() <= ENDS for m, cell in zip(cuts, base))
        assert all(len(cell) <= 2 for cell in base)
        counts.append(len(base))
        for live in range(512):
            rows = frozenset(i for i in ROWS if live >> i & 1)
            if block == 23:
                for band in range(4):
                    assert target(rows, band) == bands(rows, band)
            expected = [p for p in base if p.keys() <= rows]
            assert list(witnesses(rows, block)) == expected
    assert max(counts) == 211
    print("all masks and addresses", counts)


def packings():
    tests = 0
    controls = [0, 0, 0]
    for block, band, omitted in product(
        range(23, 29), range(4), ((), (1, 5), (0, 4, 8))
    ):
        rows = ALL - set(omitted)
        data = layout(rows, block, band)
        for i, o in ((2, 2), (3, 16), (6, 61)):
            T = ({i, i + 1, 6} & rows) - ENDS
            stage = tuple(
                0 if j == i else 1 if j in T else 2 if j in INTERIORS else 3
                for j in ROWS
            )
            caps = tuple(
                256 if j == i else 32 if j in T else 21 if j in INTERIORS else 25
                for j in ROWS
            )
            for chosen, anchor in product((ALL, T), (i, None)):
                expected = brute(rows, block, band, o, stage, caps, chosen, anchor, 3)
                got = pack(data, o, stage, caps, chosen, anchor, 3)
                assert got == expected, (
                    block,
                    band,
                    rows,
                    chosen,
                    anchor,
                    o,
                    expected,
                    got,
                )
                controls[0] += (
                    pack(data, o + 11, stage, caps, chosen, anchor, 3) != expected
                )
                controls[1] += (
                    pack(data, o, (0,) * 9, caps, chosen, anchor, 3) != expected
                )
                controls[2] += (
                    pack(data, o, stage, caps, chosen, anchor, 22) != expected
                )
                tests += 1
    assert min(controls) > 0
    print(
        "independent crossing enumerations", tests, "detected perturbations", controls
    )


def coverage():
    checked = 0
    for h, e in product(range(1, 8), range(3)):
        found = {(x.f, x.g, x.u, x.v, x.p) for x in profiles(h, e)}
        for f, g in product(range(1, h + 1), range(h + 1)):
            if min(f, g) > 1:
                continue
            for u, v, p in product(range(e + 1), range(e + 1), range(1, 212)):
                R = max(8 * f, 8 * g) + 4 * max(u, v)
                legs = 4 * (2 * h + e)
                margin = (0, 10, 17)[e]
                if p + f + u - 1 < R or p + g + v < R:
                    continue
                width = p + g + v - R + legs
                if (h + e) * width + margin < 11 * p:
                    continue
                gains = [
                    a + b + (4 * e - 4 * max(u, v) if b else 0)
                    for a, b in ((f, u), (g, v))
                ]
                price = e * (p + min(gains)) + margin + 10 * e
                price += width + 20 + (h - 1) * (p + 1) if g else h * p
                if price >= 11 * p:
                    assert (f, g, u, v, p) in found
                    checked += 1
    print("coarse rank profiles", checked)


def budgets():
    trials = 6 * 10 * 512 * 4 * 9 * 5**9 * 256
    assert trials < 2**49
    assert Fraction(251, 250) * trials * Fraction(1, 2**137) < Fraction(1, 2**88)
    assert 6 * 10 * 512 * 4 * 9 * 128 * 8 < 2**36
    assert 9 * (1 - 4) + 17 < 11
    assert all(11 * p > 9 * min(p - 4, 211) + 17 for p in range(1, 212))
    print("raw tests below 2^49, new projection error after selection below 2^-88")


if __name__ == "__main__":
    addresses()
    packings()
    coverage()
    budgets()
