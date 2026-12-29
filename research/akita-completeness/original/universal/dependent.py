from fractions import Fraction as F
from itertools import combinations

from retain import BASE, B, sample, slots
from suffix import window
from together import colors, tile

assert __debug__


def raw(r, b, J):
    k = colors[tile(r, b)]
    active = {a for a in range(4) if r in slots(k, a)}
    addresses = {}
    for j in range(64):
        i = 64 * r + j - 988
        t = i // 8
        if t not in J:
            continue
        x = i - 8 * max(a for a in (0, 27, 55, 82) if a <= t)
        if 64 * b + j >= 4 and not B & ({64 * a + j for a in active} | {x}):
            addresses[j] = x
    for L in combinations(addresses, 8):
        W = {64 * b + j for j in L}
        X = {addresses[j] for j in L}
        if W & X:
            continue
        C = BASE - X - {64 * a + j for a in active for j in L}
        assert B <= C
        if (
            len(C) >= 175
            and min(len((C - B) & set(h)) for h in (range(4, 126), range(130, 254)))
            >= 18
        ):
            return L
    return None


def profile(rank, J, zero):
    assert 0 <= rank <= 65 and not J & zero and J | zero <= set(range(65))
    assert len(J) <= rank <= 65 - len(zero)
    for a, end in [(0, 27), (27, 55), (55, 82), (82, 110)]:
        if set(range(a, end)) <= zero:
            continue
        eligible = [t for t in range(max(a + 4, 5), a + 27) if t in J or t >= 65]
        if 8 * len(eligible) < rank + 66:
            return False
    for r in range(16, 23):
        start = 4 + 8 * (r - 16)
        if set(range(start, start + 9)) <= zero:
            continue
        if any(raw(r, b, J) is None for b in range(4)):
            return False
    return True


def geometry():
    for k in (1, 6):
        assert set.union(*(slots(k, b) for b in range(4))) & set(range(12, 16)) == {15}
        for b in range(4):
            for r in slots(k, b) & set(range(12)):
                W, C = sample(k, r, b)
                eligible = [
                    u for u in range(66, 96) if not {2 * u, 2 * u + 1} & (W | B)
                ]
                assert len(eligible) >= 7
                C = (C | set(range(192, 206))) - {
                    2 * u + i for u in eligible[:7] for i in (0, 1)
                }
                C -= {
                    64 * a + j % 64 + i
                    for a in range(4)
                    if r in slots(k, a)
                    for j in W
                    for i in range(3)
                }
                C -= {(64 * r + j % 64) // 3 for j in W}
                assert B <= C and not W & C and len(C) >= 175
                assert (
                    min(len((C - B) & set(h)) for h in (range(4, 126), range(130, 254)))
                    >= 18
                )
    W = {i for i in range(4, 26) if i not in {b % 64 for b in B}}
    assert len(W) == 19
    assert 4 * (19 * 8 * 52 - 510 - 128) - 32 * (511 + 128) > 2000
    for t in range(96, 110):
        C = window(t) - {64 * a + 2 * (t - 96) + i for a in range(4) for i in range(2)}
        assert len(C) - (66 if t == 109 else 109) >= 24
    for r in range(1, 257):
        rank = 8 * 21 * r - (5629 * r // 128 if r < 64 else 5629)
        assert 4 * rank - 256 * r >= 240
    for r in range(23, 30):
        for b in range(4):
            assert raw(r, b, set(range(65, 110))) is not None
    assert 7 * 256 * 2 * 256 * F(1, 2**240) < F(1, 2**219)


if __name__ == "__main__":
    geometry()
    assert profile(65, set(range(65)), set())
    assert profile(36, set(range(29, 65)), set(range(29)))
    assert profile(64, set(range(2, 65)), set())
    print("opening 15, response supports, zero rows and dependent profiles checked")
