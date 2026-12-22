import json
from bisect import bisect_right
from fractions import Fraction as F
from itertools import combinations, pairwise
from math import ceil
from pathlib import Path

from offers import CHARGES, g
from separation import (
    COUNTS,
    PPB,
    PRICE,
    UNIT,
    WORDS,
    H,
    T,
    ceiling,
    check,
    image,
    lists,
    response,
    survival,
)

LOSS = F(631, 10**12) + F(1, 2**32)
IMAGE_LOSS = F(1, 2**48)


def band(j):
    if 96 <= j < 112:
        return 4
    if j < 80:
        return 0
    if j < 240:
        return 1
    if j < 272:
        return 2
    return 3


def front():
    groups = {r: set() for r in range(68, 109)}
    side = []
    for w in range(1024):
        j = (3 * w + 1) % 512
        assert 171 * (j - 1) % 512 == w % 512
        i = band(j)
        side.append((CHARGES[i] if i < 2 else 0, CHARGES[i] if i >= 2 else 0))
        for b in range(24, 29):
            r = (1024 * b + w - 15808) // 128
            groups[r].add(w)
    assert [sum(x) for x in zip(*side)] == lists()[0]

    def score(a, b):
        return tuple(sum(z) for z in zip(*(side[w] for w in groups[a] | groups[b])))

    pairs = {score(r, s) for r, s in combinations(groups, 2)}
    top = sorted(
        v
        for v in pairs
        if not any(z[0] >= v[0] and z[1] >= v[1] and v != z for z in pairs)
    )
    assert len(top) == 7 and all(
        any(z[0] >= v[0] and z[1] >= v[1] for z in top) for v in pairs
    )
    print("distinct and maximal weight pairs", len(pairs), len(top))
    return top


def integrate_image():
    grids = [check(*r) for r in json.loads(Path("grids.json").read_bytes())]
    cuts = sorted({0} | {x for t, _ in grids for x in t})
    out = []
    for x, y in pairwise(cuts):
        height = sum(
            n * h[bisect_right(cut, x)]
            for (cut, h), n in zip(grids, COUNTS, strict=True)
        )
        out.append((y, F(height, 512 * UNIT * WORDS)))
    return check(*zip(*out))


def integrate_response(pair):
    full, _, profiles = lists()
    cuts = sorted({0} | {x for t, _ in profiles for x in t})
    out = []
    for x, y in pairwise(cuts):
        terms = [v[bisect_right(ct, x)] for ct, v in profiles]
        total = sum(
            full[i] * terms[i] + pair[i] * max(0, terms[i + 2] - terms[i])
            for i in range(2)
        )
        out.append((y, F(total, 1024 * PRICE * H**6)))
    return check(*zip(*out))


def apply(data, fn):
    cuts, values = data
    return sum(
        F(y - x, T) * fn(v)
        for (x, y), v in zip(pairwise([0, *cuts]), values, strict=True)
    )


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    images = integrate_image()
    payment = ceil((apply(images, image) + IMAGE_LOSS) * PPB)
    assert payment == 1511781
    print("image steps and fee ppb", len(images[0]), payment)
    fees = []
    for pair in [*front(), (0, 0)]:
        raw = integrate_response(pair)
        fee = ceil(PPB * (LOSS + apply(raw, response)))
        fees.append(fee)
        average = apply(raw, lambda x: x)
        test = max(
            i for i in range(1001) if survival(average * g(F(i, 1000))) <= F(1, 250)
        )
        print(
            "pair, fee, reserve, total ppb, retained mean, test per thousand, joint ppb",
            *pair,
            fee,
            ceiling(F(fee, PPB)),
            ceil(PPB * survival(F(fee + payment, PPB))),
            ceil(PPB * average),
            test,
            ceil(PPB * survival(g(F(test, 1000)) * average)),
        )

    assert max(fees) == 1463949 and fees[-1] == 1060207
    for fee in [max(fees), fees[-1]]:
        budget = ceiling(F(fee, PPB))
        assert (
            survival(F(fee + budget, PPB))
            <= F(1, 250)
            < survival(F(fee + budget + 1, PPB))
        )


if __name__ == "__main__":
    main()
