from counts import F, Q, floor, marks, lru_cache, comb
from quotient import benefits
from math import ceil


def mask(it):
    return sum(1 << (i % 64) for i in set(j % 64 for j in it))


ALL = (1 << 64) - 1
W = [mask(range(28 + 8 * r, 36 + 8 * r)) for r in range(8)]
FF = [mask(3 * (152 + e + t) for t in range(32)) for e in (0, 1)]
EARLY = mask((22, 23))
TAIL = mask(range(4, 12))
CORE = mask([*range(4), *range(22, 24), *range(27, 47), *range(48, 52), *range(53, 64)])
Q1 = mask([12, 13])
E109 = mask([26, 27])
PARTIAL = mask([52])
A1 = [(15, 3582), (18, 4204), (21, 4205)]
C = 1024 * 14336
FIRST = F(1, 2**41) + 2 * F(comb(64, 3), 2**35)
SECOND = F(1441 * 1442, 2 * 2**29) + F(1, 2**25)
P0 = 1 - F(32792826, 10**10)
P1 = 1 - F(15, 10**10)


@lru_cache(None)
def bands(full, e):
    other = [(6991, FF[e]), (7430, FF[e] & ~mask([8, 40]))]
    eight = [(7188, FF[e])]
    base = [(3944, E109), (2266, CORE), (2065, Q1)]
    return sorted(
        base + [(g, mask([t])) for t, g in A1] + (eight if full else other),
        reverse=True,
    )


@lru_cache(None)
def gain(full, e, low, middle, e1, early, tag):
    left = ALL
    cost = 0
    for g, s in [
        (9519, low | early),
        (9333, TAIL if tag else 0),
        (8231, e1),
        (7801, middle),
        *bands(full, e),
        (1888, mask(range(6, 10))),
    ]:
        cost += 16 * (s & left).bit_count() * g
        left &= ~s
    if left & PARTIAL:
        cost += 8 * 2266
    return cost


def scenarios(full):
    for i in range(256, 384) if full else range(1024):
        start = 16768 + 11 * i
        rows = {(start + j) // 256 for j in range(11)}
        e = 1 if full else (6 + i // 128) // 8
        e1 = mask(2 * r + j for j in (0, 1) for r in rows)
        low = mask(3 * (start + j) for j in range(11))
        middle = mask(3 * (start + j) + 1 for j in range(11))
        live = {r % 8 for r in rows if r < 109}
        low |= sum(W[r] for r in live)
        for r0 in range(60):
            early = W[r0 % 8]
            if r0 < 27:
                early |= 1 << 22
            elif r0 < 55:
                early |= 1 << 23
            for tag in (True, False):
                if not tag:
                    early |= W[3] | W[4] | (1 << 22)
                for r in range(8) if full and len(live) == 1 else [-1]:
                    if r in live:
                        continue
                    extra = 0 if r == -1 else W[r]
                    yield (
                        gain(full, e, low, middle, e1, early | extra, tag),
                        i,
                        r0,
                        tag,
                        r,
                    )


def verify():
    e = F(2**28, Q) + F(11, Q**4)
    out = marks()
    assert [(i, floor(g)) for i, p, g in benefits(out)] == A1
    assert out[4] * (1 - 2 * e) > 1888
    assert out[16] * (1 - 2 * e) * (1 - 16 * F(1, Q**16) - F(1, 2**12000)) > 3944
    roots = [
        {(16768 + 11 * i) // 256 % 8 for i in range(128 * b, 128 * (b + 1))}
        for b in range(7)
    ]
    assert not set.intersection(*roots)
    assert len(set.union(*[set(range(28 + 8 * i, 36 + 8 * i)) for i in range(8)])) == 64
    assert FF[0] ^ FF[1] == mask([8, 40])
    assert FF[0] & PARTIAL == FF[1] & PARTIAL == 0
    for e0 in (0, 1):
        assert FF[e0] & (FF[e0] >> 32) == 0 and FF[e0].bit_count() == 32
    values = []
    for full in (False, True):
        v = list(scenarios(full))
        print(
            "eight active slices",
            full,
            "scenarios",
            len(v),
            "minimum gain, i, r, free, extra",
            min(v),
        )
        for tag in (False, True):
            print("free", tag, min(t for t in v if t[3] == tag))
        values.append(min(v)[0])
    v = min(values)
    error = FIRST * v + SECOND * 16 * sum(g for _, g in A1)
    print(
        "gain",
        v,
        "error",
        ceil(error),
        "raw",
        ceil(C - v + error),
        "selected",
        ceil((C - v + error / P0) / P1),
    )
    print("selected per pair", ceil((C - v + error / P0) / P1 / 512))
    print("coarse density", ceil((C - v + error) * F(1003291, 1000000)))


if __name__ == "__main__":
    verify()
