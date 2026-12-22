from fractions import Fraction as F
from itertools import combinations

q = 2**32 - 99
starts = (0, 4, 5, 6, 7)
tail = [c for c in range(1408, 2560) if (c - 1408) % 9 != 8]
anchor_rows = tuple(r for r in range(32) if r % 8 < 4)


def anchors(duplicate):
    slots = {}
    for r in (*anchor_rows, 32):
        d = 0 if r == 32 else 2
        u = next(
            j
            for j in range(2, 251)
            if (256 * r + j - d) % 6 == 0
            and ((256 * r + j - d) // 6) % 5 < 4
            and j not in {u for u, _ in slots.values()}
        )
        if duplicate and r == 25:
            u = slots[1][0]
        c = (256 * r + u - d) // 6
        assert 6 * c + d == 256 * r + u and c % 5 < 4
        slots[r] = (u, c)
        if r < 32:
            assert 6 * (c + 171) == 256 * (r + 4) + u
            slots[r + 4] = (u, c + 171)
    assert len(slots) == 33 and len({c for _, c in slots.values()}) == 33
    assert all(c < 1408 for _, c in slots.values())
    return slots


def pivots(slots):
    taken = {u for u, _ in slots.values()}
    piv = {}
    for r in range(33, 60):
        c = next(c for c in tail[1:] if 6 * c // 256 == r and 6 * c % 256 not in taken)
        u = 6 * c % 256
        piv[r] = (u, c, tail.index(c))
        taken.add(u)
    assert (
        len({c for _, c, _ in piv.values()}) == 27
        and len({i for _, _, i in piv.values()}) == 27
    )
    return piv


def layers(omit):
    return [
        b
        for b in range(16, 22)
        if all(
            r in omit
            for r in range(60)
            if 15808 + 128 * r < 1024 * (b + 1) and 15808 + 128 * (r + 1) > 1024 * b
        )
    ]


def disjoint(slots, edges):
    rows = {r + j for r in edges for j in (0, 4)}
    for p, q in combinations(sorted(rows & set(slots)), 2):
        if slots[p][0] == slots[q][0] and not (p in anchor_rows and q == p + 4):
            return False
    return True


def profile(omit, duplicate):
    slots = anchors(duplicate)
    piv = pivots(slots)
    assert set(piv).isdisjoint(slots)
    assert all(
        6 * c // 256 == r and 6 * c % 256 == u and i > 0 and tail[i] == c
        for r, (u, c, i) in piv.items()
    )
    print("omitted", sorted(omit), "repeated", duplicate, "structural", layers(omit))
    counts = []
    for s in starts:
        covered = [r for r in range(s, s + 56, 8) if not {r, r + 4} & omit]
        whole = disjoint(slots, covered)
        cut = next(
            a
            for a in range(1, len(covered) + 1)
            if disjoint(slots, covered[:a]) and disjoint(slots, covered[a:])
        )
        counts.append((len(covered), 1 if whole else 2))
        print(
            "start",
            s,
            "edges",
            covered,
            "first group length",
            len(covered) if whole else cut,
        )
    rank1 = [r for r in anchor_rows if not {r, r + 4} & omit]
    print(
        "whole-product dependencies",
        len(rank1),
        "minimum pairs",
        min(n for n, k in counts),
        "maximum groups",
        max(k for n, k in counts),
    )
    return min(n for n, k in counts), max(k for n, k in counts)


def original():
    assert len(tail) == 1024
    assert (
        max(sum((64 if d == e else 1) * 128**d for d in range(5)) for e in range(4))
        < q // 2
    )
    assert 997 * 51 < 112347 and 2 * 64 < 112347
    for sign in (-1, 1):
        for mask in (-2, -1, 0, 1, 2):
            a = mask * sign * 64
            z = []
            for _ in range(6):
                digit = (a + 4) % 8 - 4
                z.append(digit)
                a = (a - digit) // 8
            assert z == [0, 0, mask * sign, 0, 0, 0] and a == 0
    for k in range(128, 1921):
        assert all((x - k) % 2048 >= 128 for x in range(128))
    for v in range(512):
        s = 16 - (v >= 448)
        for b in range(s, s + 7):
            x, t = divmod(1024 * b + v - 15808, 128)
            assert 0 <= x <= 55
            for w in (v, v + 512):
                row, z = divmod(1024 * b + w - 15808, 128)
                assert row == x + 4 * (w != v) and z == t
                half = 2 * (t // 16) + t % 2
                indices = [
                    (128 * t + i) // 2048 * 256 + (128 * t + i) % 256
                    for i in range(128)
                ]
                assert indices == list(range(128 * half, 128 * half + 128))
    assert F(54, 2**128) < F(1, 2**122)
    e = F(251, 250) * F(54, 2**128) * 6916000
    assert e < F(1, 10**29)
    print("word slots verified for 512 channels and all 1793 disjoint shifts")
    print("tail pivots", sorted((r, *a) for r, a in pivots(anchors(False)).items()))
    print("per family lower count 3^", 997 * 128 * 2048)
    assert profile(set(), False) == (7, 1)
    assert profile(set(range(16)) | {17, 18, 19}, False) == (5, 1)
    assert profile(set(range(12, 22)), True) == (5, 2)
    assert 91500 + F(251, 250) * F(128, 100000) * (6916000 - 91500) < 100309


if __name__ == "__main__":
    original()
