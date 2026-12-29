from itertools import combinations

from retain import BASE, slots
from together import colors, tile

assert __debug__


def geometry(r, b):
    k = colors[tile(r, b)]
    active = [a for a in range(4) if r in slots(k, a)]
    occupied = set.union(*(slots(k, a) for a in range(4)))
    if r in (14, 15):
        L = range(4, 26)
        W = {64 * b + j for j in L}
        C = BASE - {64 * a + j for a in range(4) for j in L}
        return W, C, []
    if r < 12:
        allowed = [
            t
            for t in range(66, 109)
            if (t >= 96 or 14 not in occupied) and (t < 96 or 15 not in occupied)
        ]
        options = [
            j
            for j in range(max(0, 4 - 64 * b), 62)
            if (64 * r + j) % 3 == 0 and 3 <= (64 * r + j) // 3 < 252
        ]
        for loc in combinations(options, 14):
            W = {64 * b + j for j in loc}
            src = {(64 * r + j) // 3 for j in loc}
            if W & src:
                continue
            frozen = src | {
                64 * a + j + i for a in active for j in loc for i in range(3)
            }
            donors = [t for t in allowed if not {2 * t, 2 * t + 1} & W][:7]
            if len(donors) < 7:
                continue
            C = BASE - frozen - {2 * t + i for t in donors for i in (0, 1)}
            if len(C) >= 130:
                return W, C, donors
    else:
        assert 23 <= r <= 29
        options = {}
        for j in range(64):
            i = 64 * r + j - 988
            if 65 <= i // 8 < 110 and 64 * b + j >= 4:
                options[j] = i - 8 * max(t for t in (0, 27, 55, 82) if i >= 8 * t)
        for loc in combinations(options, 8 if (r, b) == (29, 0) else 9):
            W = {64 * b + j for j in loc}
            frozen = {options[j] for j in loc}
            if W & frozen:
                continue
            C = BASE - frozen - {64 * a + j for a in active for j in loc}
            if min(len(C & set(h)) for h in (range(130, 254), range(4, 126))) >= 90:
                return W, C, []
    raise AssertionError((r, b))


def test():
    for b in range(4):
        for r in [*range(12), 14, 15, *range(23, 30)]:
            W, C, donors = geometry(r, b)
            assert min(W) >= 4 and W.isdisjoint(C)
            k = colors[tile(r, b)]
            h = [slots(k, a) for a in range(4)]
            if r in (14, 15):
                assert len(W) == 22 and sum(len(v & set(range(12, 23))) for v in h) <= 8
                assert (
                    4 * (19 * 8 * 52 - 1022 - 510 - 7 * 128) - 32 * (511 + 128) > 1000
                )
                continue
            if r < 12:
                prior = sum(len(v & set(range(23))) for v in h) - 1
                assert prior <= 15 and len(C) >= 130 and len(donors) == 7
                assert 2 * (len(C) - 65 - 42) * 1024 - 32768 > 10000
                for s in (1, 2):
                    assert (
                        7200 * len(W)
                        - (8 // s) * (5112 + 4096 + 1024 * s + 128 * prior)
                        - 2048 * s
                        >= 700
                    )
            else:
                prior = sum(len(v) for v in h) - 1
                assert prior <= 19 and len(C) >= 180
                assert 2 * (90 - 66) * 1024 - 32768 > 15000
                for s in (1, 2):
                    assert (
                        4 * ((len(W) - 1) * 1024 * s - 5112 - 128 * prior) - 2048 * s
                        >= 500
                    )
    print("84 calls verified")


if __name__ == "__main__":
    test()
