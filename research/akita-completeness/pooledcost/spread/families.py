from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb, ceil

Q = 2**32 - 99


def peak(m):
    n = 512 * (m - 1)
    return F(
        sum(
            (-1) ** a * comb(1024, a) * comb(1023 + n - m * a, 1023)
            for a in range(n // m + 1)
        ),
        m**1024,
    )


def rows(r):
    return {c for c in range(2560) if 256 * r <= 6 * c and 6 * c + 5 < 256 * (r + 1)}


def positions(r):
    return {c // 5 for c in rows(r)}


def blocks(r):
    return {
        h for h in positions(r) if 256 * r <= 30 * h and 30 * h + 29 < 256 * (r + 1)
    }


def cost(r):
    s = rows(r)
    lo = sum(c % 5 < 4 for c in s)
    hi = len(s) - lo
    assert len(positions(r)) <= 10
    return lo, hi, 1024 * (23 * lo + 17 * hi - 6)


def pivot(n, power, bits):
    lower = sum(c % 5 != 4 for c in range(2560 - n, 2560))
    upper = n - lower
    assert lower <= 1023 < n
    assert 7 * lower + 4 * upper - (7 * lower + 4 * (1023 - lower)) == 4 * (n - 1023)
    for low in range(lower + 1):
        top = min(1023 - low, upper)
        partial = min(top, lower - low)
        assert 128**low * 16 ** (top - partial) * 17**partial <= 128**lower * 16 ** (
            1023 - lower
        )
    cells = (n + 4) // 5
    assert 2 * power * cells * 99 < 2**32
    density = F(2**32, 2**32 - 99 * cells * power)
    tail = F(2**11, 2 ** (4 * (n - 1023) * power)) * density
    assert 2**bits * tail < F(3, 4)
    print("tail length coefficients exponent", n, power, bits)
    return tail


def ambient():
    for m, bits in [(16, 17), (128, 23)]:
        a = peak(m)
        assert 0 < a and a**2 * 2**bits < 1
        print("length twice bits peak per trillion", m, bits, ceil(a * 10**12))
    assert 2 * 10 * 1024 * 2048 * 99 < 2**32
    for r in range(56):
        assert not (positions(r) & positions(r + 4))
    coeff = Counter(cost(r) for r in range(60))
    print("lower top and bits by row count", sorted(coeff.items()))
    global_bits = min(c[2] for c in coeff)
    assert global_bits == 927744
    for excess, label in [(64, "ambient"), (131072, "ambient simultaneous")]:
        margin = global_bits - 10 - excess
        assert F(448 * 2**excess, 2**global_bits) + F(1, 2**1000000) < F(1, 2**margin)
        print(label, margin)
    assert all(len(blocks(r)) >= 7 for r in range(60))
    assert all(not (blocks(r) & blocks(s)) for r, s in combinations(range(60), 2))
    per = 1024 * (7 * (4 * 23 + 17) - 6)
    assert per == 775168
    edges = [{r, r + 4} for r in range(56)]
    pairs = sum(not (e & f) for e, f in combinations(edges, 2))
    for e, f in combinations(edges, 2):
        if e & f:
            assert all((e & f) <= g for g in edges if e & g and f & g)
    t = pivot(1152, 2048, 1056756)
    assert t < F(1, 2**1000000)
    bad = pairs * 16 * F(2 * 2**131072, 2**per) ** 2
    coarse = 3136 * 16 * F(2 * 2**131072, 2**per) ** 2
    assert bad <= coarse < F(1, 2**1288000)
    assert t + bad < F(1, 2**1056756)
    print("disjoint pairs simultaneous exceptional exponent", pairs, 1056756)


def local():
    chosen = {min(blocks(r)) for r in range(60)}
    assert len(chosen) == 60 and Q**24 > 2**767
    for start, width in ((281, 25), (282, 24)):
        words = (512 - start) * 1024 + width * 60 - sum(x >= start for x in chosen)
        n = min(1152, 5 * (512 - start))
        bits = 4 * (n - 1023) - 12
        t = pivot(n, 1, bits)
        assert t + 224 * 2**64 * F(8**64, Q**width) < F(1, 2**bits)
        print("local start words exponent", start, words, bits)


def placement():
    for r in range(65, 109):
        whole = [
            i
            for i in range(1024)
            if 256 * r <= 16768 + 11 * i and 16768 + 11 * i + 10 < 256 * (r + 1)
        ]
        assert len(whole) >= 11 and 64 * len(whole) > 6 * r
    for c in range(256):
        hits = [
            divmod(256 * r + c - 16768, 11)
            for r in range(65, 110)
            if 0 <= 256 * r + c - 16768 < 11264
        ]
        assert len(set(i for i, _ in hits)) == 44
        assert set(Counter(u for _, u in hits).values()) == {4}
    for v in range(1024):
        assert sum((1024 * b + v) // 16 % 3 == 0 for b in range(12)) == 4
    for v in range(512):
        late = [
            (1024 * b + v + w - 15808) // 128 for b in range(24, 29) for w in (0, 512)
        ]
        assert (
            min(late) >= 68 and max(late) <= 108 and len({r % 11 for r in late}) == 10
        )
    for a in range(60):
        live = {r + t for r in range(56) if a not in (r, r + 4) for t in (0, 4)}
        assert all(live & set(range(s, e)) for s, e in [(0, 32), (32, 60)])
        for b in range(15, 30):
            assert any(
                1024 * b <= 15808 + 128 * r + k
                and 15808 + 128 * r + k + 64 <= 1024 * (b + 1)
                for r in live | set(range(66, 109))
                for k in [0, 64]
            )
    reserve = 45 * F(1, 2**63) + F(1, 2**64) + F(1, 2**94)
    reserve += 12 * (F(1, 16**128) + F(1, 2**390)) + 36 * F(1, Q**4)
    reserve += F(15, 16**128) + F(1, Q**2048) + F(1, 2**128) + F(1, 2**507)
    assert F(201, 200) * reserve < F(1, 2**48)
    print("activation, low sources and physical placements checked")


def repeated():
    holes = set(range(4))
    for a in range(4):
        shift = 88 if a < 2 else -88
        for c in range(64 * a + 4, 64 * a + 12):
            holes.update((c, c + shift))
            assert 32 <= c + shift < 216 and (c + shift) // 64 != a
    assert {68, 69, 156, 157} <= holes
    holes.update(range(12, 34))
    assert set(range(11)) <= holes
    anchors = set()
    for r in range(60):
        c, rem = divmod(256 * r + 12 + 8 * (r % 3), 6)
        assert rem == 0 and c in rows(r)
        assert c not in {68, 69, 156, 157}
        anchors.add(c)
    keep = {
        c for c in range(2560) if all((6 * c + d) % 256 not in holes for d in range(6))
    }
    keep.difference_update({68, 69, 156, 157})
    assert not keep & anchors
    keep.update(anchors)
    assert len(anchors) == 60
    for r in range(60):
        active = {j for j in range(256) if (256 * r + j) // 6 in keep}
        assert active & holes == set(range(12 + 8 * (r % 3), 18 + 8 * (r % 3)))
    for r in range(56):
        assert r % 3 != (r + 4) % 3
    assert 2 * sum(128**d for d in range(5)) < Q // 2
    marker = min(keep.intersection(range(1100, 1400)))
    assert marker not in anchors
    assert 22 * F(2 * (ceil(F(Q, 8)) + 2), Q) ** 256 < F(1, 2**507)
    print(
        "anchors retained marker exponents",
        len(anchors),
        len(keep),
        marker,
        2048 * len(keep) - 60,
        2048 * len(keep) - 61,
    )
    print("no period through", max(marker, 2559 - marker))


if __name__ == "__main__":
    assert __debug__
    ambient()
    local()
    placement()
    repeated()
