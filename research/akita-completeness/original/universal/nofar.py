from nearjoint import p
from together import bands, touched, union
from twohole import entropy

assert __debug__


def correction():
    for k in range(7):
        for i in range(8):
            hits = {(16768 + 1408 * i + j) // 256 for j in range(256, 640)}
            assert len(hits) == 2 and min(hits) >= 66 and max(hits) <= 106
            C = set(range(256, 640))
            for b in range(4, 10):
                H = bands(k, b) & set(range(12, 23))
                assert len(H) <= 2
                for r in H & {14, 15}:
                    for t in hits | {109}:
                        if 32 * (r - 12) <= t < 32 * (r - 11):
                            C -= {64 * b + 2 * (t % 32) + z for z in [0, 1]}
            assert len(C) >= 360 and (i >= 6 or len(C) >= 368)
    cost = 0
    for r in range(1, 257):
        R = 8 * 360 * r - (1536 * r // 128 if r < 64 else 1536) - 2558
        if r == 1:
            assert R == 310
            cost += 2 * 4**2 * p(2 * R - 128)
            R += 8 * 8
        cost += 2 * 4**8 * p(min(2 * R - 512 * r, 2000))
    assert 7 * cost < p(210)
    print("correction ok")


def high():
    assert 4 * (192 * 64 - 2558 - 4088 - 5 * 128) - 4096 > 10000
    assert 4 * (448 * 64 - 2558 - 4088 - 5 * 128) - 4096 > 60000
    scores = []
    for k in range(7):
        for b in range(4, 10):
            h = bands(k, b)
            for r in sorted(h & set(range(12))):
                safe = set(range(64))
                if 6 in h:
                    safe -= set(range(3, 39))
                if 15 in h:
                    safe -= {26, 27}
                for j in h & set(range(12)):
                    assert all(not 129 <= (64 * j + u) // 3 <= 140 for u in safe)
                W = {u for u in safe if (64 * r + u) % 3 == 0}
                mods = {(64 * r + u) // 3: 256 if u + 1 in safe else 16 for u in W}
                C = sorted(mods)
                late = union(touched(v) for v in h if v >= 23)
                ts = set(range(66, 109)) - late
                if 14 in h:
                    ts -= set(range(66, 96))
                if 15 in h:
                    ts -= set(range(96, 109))

                def good(t, C=C, b=b):
                    E = {
                        (8 * (256 * t - 16768 + z) + j) // 11
                        for z in C
                        for j in range(8)
                    }
                    P = {(11 * i + j) // 8 % 1408 for i in E for j in range(11)}
                    return all(p < 640 and p // 64 != b for p in P)

                ts = sorted(t for t in ts if good(t))
                if 6 in h:
                    assert len(ts) >= 8 and not h & {14, 15}
                    bits = extra = 0
                    groups = set()
                    for t in ts[:8]:
                        digits = {
                            8 * (256 * t - 16768 + c) + j for c in C for j in range(8)
                        }
                        G = {u // 11 for u in digits}
                        assert G.isdisjoint(groups)
                        groups |= G
                        extra += sum(11 * i + 10 not in digits for i in G) * 256
                        bits += sum(
                            256
                            * entropy(
                                8,
                                4 if u % 11 == 10 else 8,
                                mods[(u // 8 + 16768) % 256],
                            )
                            for u in digits
                        )
                    bits = bits // 8000 - (extra + 2) // 3
                else:
                    assert ts
                    bits = (8 * 2048 - 2 * 256) * len(C) // 3
                for s in (1, 2):
                    d = 2558 + 4088 + 128 * (len(h) - 1)
                    scores.append((bits - 8 // s * d - s * 2048, k, b, r, s))
    print("scores", min(scores))
    assert min(scores)[0] > 1000


if __name__ == "__main__":
    correction()
    high()
    from fractions import Fraction as Q

    assert p(1290) + p(210) + p(7700) + p(2000) + p(187) + 20 * p(178) + 2**33 * p(
        1000
    ) + Q(101, 100) * p(175) < p(173)
