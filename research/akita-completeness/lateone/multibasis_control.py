from bisect import bisect_right
from collections import Counter
from itertools import accumulate, product

from basis import frozen_four, profiles
from controls import bands, linear_slots
from multibasis import EMPTY, geometry, restricted
from rankone import ALL, INTERIORS, ROWS, pack, subsets


def brute(block, band, o, q, anchors, stationary, stage, caps):
    target = bands(ALL, band)
    cuts = []
    whole = [[] for _ in ROWS]
    for pieces in linear_slots(ALL, block):
        if len(pieces) == 1 and len(next(iter(pieces.values()))) == 11:
            i, sites = next(iter(pieces.items()))
            whole[i].append(len(sites - target))
        else:
            step = min(stage[i] for i in pieces)
            new = anchors.isdisjoint(pieces)
            cuts.append(
                [
                    (
                        i,
                        len(sites) * (stage[i] == step),
                        len(sites - target),
                        len(sites - target) * new,
                    )
                    for i, sites in pieces.items()
                ]
            )
    fee = [list(accumulate(sorted(row))) for row in whole]
    best = 0
    for choices in product((False, True), repeat=len(cuts)):
        width = list(caps)
        outer = [min(o, q - len(anchors)) if i in stationary else o for i in ROWS]
        later = [q] * 9
        for used, cut in zip(choices, cuts):
            if used:
                for i, size, cost, remainder in cut:
                    width[i] -= size
                    outer[i] -= cost
                    later[i] -= remainder
        if min(width + outer + later) < 0:
            continue
        score = sum(choices)
        for i in ROWS:
            budget = outer[i] if i in anchors else min(outer[i], later[i])
            score += min(width[i] // 11, bisect_right(fee[i], budget))
        best = max(best, score)
    return best


def layouts():
    count = Counter()
    orders = (
        (frozenset((1, 3)), frozenset((2, 4))),
        (frozenset((2, 5)), frozenset((0, 4, 6, 8))),
        (frozenset((3, 4, 7)), frozenset((2, 6))),
        (frozenset((1, 3, 5)), EMPTY),
    )
    for block, band in product(range(23, 29), range(4)):
        for S, stationary in orders:
            for o, q in ((6, 3), (17, 12), (33, 23)):
                stage = [0 if i in S else 1 if i in INTERIORS else 2 for i in ROWS]
                caps = [256 if i in S else 47 + (i * 11 + band) % 25 for i in ROWS]
                expected = brute(block, band, o, q, S, stationary, stage, caps)
                data = restricted(block, band, o, q, S, stationary)
                assert expected == pack(data, o, stage, caps)
                count["direct"] += 1
                data = restricted(block, band, o, q, S)
                count["without stationary"] += expected != pack(data, o, stage, caps)
                raw = geometry(block, band)
                count["without post cap"] += expected != pack(raw, o, stage, caps)
                single = frozenset((min(S),))
                data = restricted(block, band, o, q, single, stationary)
                other = pack(raw, o, stage, caps, ALL, min(S), q, stationary)
                assert pack(data, o, stage, caps) == other
                count["single anchor"] += 1
                count["one anchor instead"] += expected != other
    assert min(count.values()) > 0
    print("direct cut choices and perturbations", dict(count))


def deciding():
    tested, loose, changed = 0, 0, 0
    for data, o, p in profiles(32):
        if o < 3:
            continue
        for X in subsets(INTERIORS, 3):
            if not frozen_four(data, o, p, X):
                continue
            C = INTERIORS - X
            for A in subsets(X, 2):
                stage = [int(i not in A | C) for i in ROWS]
                caps = [p if i in C else 64 + o if i in A else p + 2 for i in ROWS]
                raw = brute(data.block, data.band, o, o, EMPTY, EMPTY, stage, caps)
                assert raw == pack(data, o, stage, caps)
                if o == 3:
                    loose += raw >= p
                    continue
                score = brute(data.block, data.band, o, o - 2, A, C, stage, caps)
                shape = restricted(data.block, data.band, o, o - 2, A, C)
                assert score == pack(shape, o, stage, caps) and score < p
                tested += 1
                assert raw < p
                changed += raw != score
    assert tested == 30 and loose == 15 and changed
    print(
        "minimum rank four",
        tested,
        "direct failures",
        changed,
        "changed by post caps, passes at excluded o=3",
        loose,
    )


if __name__ == "__main__":
    layouts()
    deciding()
