from fractions import Fraction as F
from itertools import combinations

from suffix import window
from together import bands, colors, tile

assert __debug__
B = {
    34,
    35,
    36,
    39,
    40,
    41,
    42,
    43,
    44,
    46,
    55,
    56,
    57,
    58,
    60,
    61,
    62,
    63,
    64,
    65,
    98,
    99,
    100,
    103,
    104,
    105,
    109,
    110,
    119,
    120,
    122,
    123,
    125,
    126,
    127,
    128,
    129,
    141,
    143,
    168,
    169,
    170,
    171,
    172,
    173,
    184,
    185,
    186,
    187,
    188,
    189,
    190,
    191,
    206,
    207,
    233,
    234,
    235,
    236,
    237,
    248,
    249,
    250,
    252,
    253,
}
BASE = set(range(4, 254))
CALLS = []


def slots(k, b):
    return bands(k, b) | ({29} if colors[tile(29, b)] == k else set())


def sample(k, r, b):
    active = {a for a in range(4) if r in slots(k, a)}
    total = sum(len(slots(k, a)) for a in range(4))
    early = sum(len(bands(k, a) & set(range(15))) for a in range(4))
    assert total <= 20 and early <= 12
    if r < 12:
        assert len(active) == 2
        options = [
            j
            for j in range(4, 62)
            if (64 * r + j) % 3 == 0 and 3 <= (64 * r + j) // 3 < 252
        ]
        for loc in combinations(options, 8):
            W = {64 * b + j for j in loc}
            frozen = {(64 * r + j) // 3 for j in loc} | set(range(192, 206))
            if W & frozen or W & B:
                continue
            frozen |= {64 * a + j + i for a in active for j in loc for i in range(3)}
            d = 5112 + 128 * (early - 1)
            assert min(7200 * 8 - (8 // s) * d - 2048 * s for s in [1, 2]) >= 530
            C = BASE - frozen
            if not B <= C or len(C) < 175:
                continue
            if (
                min(
                    len((C - B) & set(half))
                    for half in [range(4, 126), range(130, 254)]
                )
                < 18
            ):
                continue
            return W, C
    else:
        assert 15 <= r <= 29
        options = {}
        for j in range(2, 64):
            i = r * 64 + j - 988
            t = i // 8
            if 0 <= t < 60 or 65 <= t < 110:
                start = max(s for s in (0, 27, 55, 82) if s <= t)
                options[j] = i - 8 * start
        for loc in combinations(
            [
                j
                for j in options
                if not B & ({64 * a + j for a in active} | {options[j]})
                and 64 * b + j >= 4
            ],
            8,
        ):
            W = {64 * b + j for j in loc}
            frozen = {options[j] for j in loc}
            if W & frozen or W & B:
                continue
            frozen |= {64 * a + j for a in active for j in loc}
            d = 5112 + 128 * (total - 1)
            assert min(4 * (8192 * s - d) - 2048 * s for s in [1, 2]) >= 530
            C = BASE - frozen
            if not B <= C or len(C) < 175:
                continue
            if (
                min(
                    len((C - B) & set(half))
                    for half in [range(4, 126), range(130, 254)]
                )
                < 18
            ):
                continue
            return W, C
    raise AssertionError((k, r, b))


def calls():
    assert len(B) == 65 and B <= set(range(32, 254))
    assert not {i % 64 for i in B} & (set(range(16, 32)) | set(range(47, 55)))
    assert all(
        not ({12, 13} <= set.union(*(slots(k, b) for b in range(4)))) for k in range(7)
    )
    for b in range(4):
        for r in range(30):
            if 12 <= r <= 14:
                continue
            k = colors[tile(r, b)]
            W, C = sample(k, r, b)
            assert W.isdisjoint(C)
            assert len(C) >= 175 and min(W) >= 4
            hi = sorted((C - B) & set(range(130, 254)))[:18]
            lo = sorted((C - B) & set(range(2, 126)))[:18]
            assert len(hi) == len(lo) == 18
            assert B <= C - set(hi) - set(lo)
            CALLS.append(C - set(hi) - set(lo))
    assert len(CALLS) == 108
    print("correction calls", len(CALLS), "minimum F support", min(map(len, CALLS)))


def loss(n):
    return F(1, 2 ** min(n, 1000))


def budget():
    assert 511 + 2047 + 2044 + 255 * 2 == 5112
    assert 2 * (18 * 1024) - 32768 >= 4096
    assert 2 * ((175 - 109) * 1024) - 32768 >= 4096
    assert 4 * (16 * 8 * 52 - 511 - 3 * 128) - 32 * (511 + 128) > 2000
    assert 4 * (8 * 1024 - 2 * 511 - 3 * 128) - 32 * 128 > 2000
    d = 511 * 2 + 4 * 128
    for t in range(65, 110):
        C = window(t)
        if t <= 95:
            C -= {64 * b + 2 * (t - 64) + j for b in range(4) for j in (0, 1)}
        p = 65 if t == 65 else 66 if t == 109 else 109
        assert len(C) - p >= 26
        if t == 66:
            assert len(C) == 204
    anchor = F()
    for r in range(1, 2049):
        rank = 95 * r - (d * r // 128 if r < 64 else d)
        bits = max(2 * rank, (8 * rank - 42 * r) // 3) - 32 * (2 * r - 1)
        assert bits >= 178
        anchor += 4 * loss(bits)
    assert 7 * 2 * 4096 * anchor < loss(159)
    for start in (0, 27, 55, 82):
        assert sum(start + t not in range(60, 65) for t in range(4, 27)) >= 18
    for r in range(1, 257):
        rank = 8 * (144 - 110) * r - ((d + 4095) * r // 128 if r < 64 else d + 4095)
        assert 4 * rank - 256 * r >= 650
        rank = 8 * (86 - 65) * r - (1023 * r // 256 if r < 128 else 1023)
        assert 4 * rank - 64 * r >= 550
    total = loss(159) + loss(175) + 16 * loss(178) + loss(173) + 2**40 * loss(530)
    assert total < loss(157)
    print("anchor < 2^-159, joint failure < 2^-157")


if __name__ == "__main__":
    calls()
    budget()
