import itertools
from collections import Counter
from fractions import Fraction as F

Q = 2**32 - 99
SEL = F(251, 250)


def base():
    active = [43 * i + 5 for i in range(60)]
    assert active[-1] == 2542 and min(active) >= 5
    assert all(128 ** (k % 5) < Q // 2 for k in active)
    rows = []
    for i, c in enumerate(active):
        raw = [divmod(6 * c + j, 256) for j in range(6)]
        assert all(b == i and k == 30 + 2 * b + j for j, (b, k) in enumerate(raw))
        rows.append({k for b, k in raw})
    for i in range(6):
        pivots = [min(r) + i for r in rows]
        for j in range(60):
            assert all(pivots[t] < min(rows[j]) + i for t in range(j))
        assert max(pivots) == 148 + i
    late = [
        tuple((256 * x + k - 16768) % 11 for k in range(256)) for x in range(68, 109)
    ]
    assert all([r[160:171].count(k) for k in range(11)] == [1] * 11 for r in late)
    assert all(late[i] == late[i % 11] for i in range(len(late)))
    assert {r[160:171].index(0) for r in late[:11]} == set(range(11))
    assert 256 * 68 >= 16768 and 256 * 109 <= 16768 + 1024 * 11
    pieces = (Q + 7) // 8 + 2
    loss = 22 * F(pieces, Q) ** 256
    assert loss < F(1, 2**760)
    assert SEL * (loss + F(1, 2**128)) < F(1, 2**100)
    assert SEL * (F(1, 2**4083) + F(1, 2**128)) < F(1, 2**100)
    print(
        "first and last active column, pivot maximum, first late pivot, pieces",
        active[0],
        active[-1],
        153,
        160,
        pieces,
    )


def signed_layout():
    for r in range(128):
        singleton = 0
        pair = Counter()
        for s in range(128):
            x = (r - s) % 128
            group, index = divmod(x, 16)
            y = ((-group) % 8) * 16 + index
            t = (y + s) % 128
            if t == r:
                singleton += 1
            else:
                pair[t] += 1
        assert singleton == 32
        assert pair == Counter({(r + 32 * k) % 128: 32 for k in range(1, 4)})
    print(
        "physical rotations, singleton shifts, partners, shifts per partner",
        128,
        32,
        3,
        32,
    )


def label(b, p):
    k = 1024 * b + p
    if k < 15808:
        x = (k - 12288) // 32
        assert 0 <= x <= 108
        return ("E", x)
    x, d = divmod(k - 15808, 128)
    if x < 60:
        t = ("L", x)
    elif x == 60:
        return ("0", 60)
    else:
        assert 68 <= x <= 108
        t = ("T", x % 11)
    return t, 2 * (d // 16) + d % 2


def compare_forward():
    by_position = {}
    for x in list(range(60)) + list(range(68, 109)):
        t = ("L", x) if x < 60 else ("T", x % 11)
        for q in range(8):
            for digit in range(8):
                for half in range(2):
                    k = 15808 + x * 128 + q * 16 + digit * 2 + half
                    by_position[divmod(k, 1024)] = (t, 2 * q + half)
    counts = Counter()
    for j in range(512):
        mid = next(r for r in range(512) if (3 * r + 1) % 512 == j)
        low = next(r for r in range(512) if 3 * r % 512 == j)
        pairs = [mid, mid + 512, low, low + 512]
        assert len(set(pairs)) == 4
        assert mid % 2 != low % 2

        def blocks(p):
            return set(range(15, 22) if p % 512 >= 448 else range(16, 23)) | set(
                range(24, 29)
            )

        union = set.union(*(blocks(p) for p in pairs))
        used = set()
        for p in pairs:
            assert len(blocks(p)) == 12
            for b in sorted(union):
                key = label(b, p)
                if key[0] in ("E", "0"):
                    assert b not in blocks(p)
                    assert (b, p) not in by_position
                    counts[key[0]] += 1
                    continue
                assert by_position[(b, p)] == key
                assert key not in used, (j, b, p, key)
                used.add(key)
                counts["used" if b in blocks(p) else "extra"] += 1
        counts["columns"] += 1
    assert counts["used"] == 512 * 48
    print("joint low and middle layout", sorted(counts.items()))


def periodic():
    for r in range(512):
        e = list(range(15, 22) if r >= 448 else range(16, 23))
        for pieces in (e[:4] + [24, 25], e[4:] + [26, 27, 28]):
            rows = [(1024 * b + p - 15808) // 128 for b in pieces for p in (r, r + 512)]
            early = [x for x in rows if x < 60]
            late = rows[len(early) :]
            assert len(set(rows)) == len(rows) == 12
            assert min(early) >= 0 and max(early) < 60 and len(early) <= 8
            assert min(late) >= 68 and max(late) <= 108 and len(late) <= 6
            for g in [early, late]:
                assert all(b - a == 4 for a, b in itertools.pairwise(g))
    print("periodic group sizes and number of columns", 6, 6, 512)


if __name__ == "__main__":
    base()
    signed_layout()
    compare_forward()
    periodic()
