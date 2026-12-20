from collections import Counter
from itertools import combinations
from types import SimpleNamespace

from basis import moving_two
from controls import brute
from groups import last_cost
from projection import ALL, MID, OUT, layouts
from rankone import layout
from thin import pack


def touching(geo, selected, caps):
    order = [int(i not in selected) for i in range(9)]
    widths = [caps[i] if i in selected else 0 for i in range(9)]
    return pack(geo.rows, widths, order)


def cut(geo, j, held):
    return last_cost(SimpleNamespace(layout=geo), j, held)


def control_three():
    count = tested = 0
    for geo in layouts(9, 2, 22):
        count += 1
        p = 22 + geo.o
        for X in map(set, combinations(MID, 2)):
            whole = [geo.H if i in X else p + 1 for i in range(9)]
            if pack(geo.rows, whole, [int(i in OUT) for i in range(9)]) < p:
                tested += 5
                continue
            for extra in MID - X:
                T = X | {extra}
                limit = list(whole)
                r = min(p, touching(geo, T, whole))
                for i in MID - T:
                    available = r + (r + cut(geo, i, T)) // 10
                    if geo.o < 7:
                        available = min(available, 6 + (6 + cut(geo, i, set())) // 10)
                    limit[i] = min(p, available)
                assert pack(geo.rows, limit, [int(i in OUT) for i in range(9)]) < p
                tested += 1
    print("fixed triples", count, tested)
    assert count == 3170 and tested == 332850


def frozen(geo, X):
    p = 32 + geo.o
    caps = [geo.H if i in X else p + 4 if i in OUT else p for i in range(9)]
    if pack(geo.rows, caps, [int(i in OUT) for i in range(9)]) < p:
        return False
    for x in X:
        whole = list(caps)
        whole[x] = p + 7
        order = [int(i == x) + 2 * int(i in OUT) for i in range(9)]
        if pack(geo.rows, whole, order) < p:
            return False
    for last in MID - X:
        T = X | {last}
        k = min(p, touching(geo, T, caps)) + 4
        for_trial = list(caps)
        for j in MID - T:
            for_trial[j] = min(p + 1, k + (k + cut(geo, j, T)) // 10)
        order = [int(i not in T) + int(i in OUT) for i in range(9)]
        if pack(geo.rows, for_trial, order) < p:
            return False
    return True


def control_four():
    stats = Counter()
    for geo in layouts(9, 2, 32):
        stats["profiles"] += 1
        _, block, band, o = geo.pos
        p = 32 + o
        if o < 3:
            continue
        data = layout(ALL, block, band)
        for X in map(frozenset, combinations(MID, 3)):
            if not frozen(geo, X):
                continue
            stats["marks"] += 1
            for omitted in X:
                A = X - {omitted}
                caps = [
                    geo.H if i in A else p + 2 if i in OUT | {omitted} else p
                    for i in range(9)
                ]
                order = [int(i in OUT or i == omitted) for i in range(9)]
                values = []
                for j in A:
                    exact = brute(ALL, block, band, o, order, caps, ALL, j, o - 2)
                    assert exact == moving_two(data, o, p, X, A, j, o - 2)
                    wrong = moving_two(data, o, p, X, A, j, o)
                    stats["anchors"] += 1
                    stats["changed without q"] += int(wrong != exact)
                    stats["new passes without q"] += int(wrong >= p > exact)
                    values.append(exact)
                assert min(values) < p
    print("anchor controls", dict(stats))
    assert stats["profiles"] == 2070 and stats["new passes without q"] > 0


if __name__ == "__main__":
    control_three()
    control_four()
