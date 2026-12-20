from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product

Q = 2**32 - 99


def encode(v, base, count):
    digits = []
    for _ in range(count):
        r = (v + base // 2) % base - base // 2
        digits.append(r)
        v = (v - r) // base
    return digits


def hybrid():
    base = 8
    for levels in (1, 2, 3, 4):
        values = {
            w: (encode(w, base, levels), encode(-w, base, levels))
            for w in range(base**levels)
        }
        for signs in product(range(2), repeat=levels):
            tuples = {
                tuple(d[s][i] for i, s in enumerate(signs)) for d in values.values()
            }
            assert len(tuples) == base**levels
            parity = Counter((*x[:-1], x[-1] % 2) for x in tuples)
            assert set(parity.values()) == {base // 2}
    for x in range(-4, 4):
        assert (encode(x, 8, 1)[0] == -encode(-x, 8, 1)[0]) == (x != -4)
    assert encode(64, 128, 5)[0] == encode(-64, 128, 5)[0] == -64
    print("all signed permutations and top parities through four levels")


def intervals():
    b = 128
    bound = Q // 2
    fringe = set()
    per_word = 16 * 127**4
    for t in range(-63, 64):
        for u in range(-63, 64):
            r = t + b * u
            if abs(r) < 50:
                fringe.add(r)
            size = sum(abs(r + i * b**4) <= bound for i in range(-9, 10))
            assert size == 16 - int(abs(r) < 50)
    assert fringe == set(range(-49, 50))
    assert b**2 - 63 * (b + 1) > 50
    assert per_word - len(fringe) == 4162314157
    print("verified the signed digit endpoints and", per_word - len(fringe), "choices")


def early_count():
    counts = [[] for _ in range(60)]
    starts = [defaultdict(list), defaultdict(list)]
    for h in range(512):
        start = 30 * h // 256
        for d in range(5):
            r, k = divmod(30 * h + 6 * d, 256)
            if k > 250:
                continue
            if start == r:
                counts[r].append(d)
            if d != 4:
                starts[int(r >= 32)][k].append(h * 5 + d)
    totals = [sum(map(len, x.values())) - len(x) for x in starts]
    assert totals == [949, 815]
    rank = 0
    for r, vals in enumerate(counts):
        den = (15 ** vals.count(4) * 127 ** (len(vals) - vals.count(4))) ** 2048
        exp = (r + 17) * 6144
        rank += 1 << max(0, 200000 + exp - (den.bit_length() - 1))
    masks = 4097**64
    lift = 4 * 2**256 * masks * Q**256
    normal = sum(F(2 * masks * Q**128, 127 ** (16 * n)) for n in totals)
    bound = F(rank * lift * 2**100, 2**200000) + normal + F(1, 2 ** (31 * 2048))
    assert bound * 2**45757 < 1
    print("common-row count via inverse packing and dyadic upper sums")


def forward():
    used = [set() for _ in range(15)]
    rows = defaultdict(list)
    for i in range(1024):
        for slot in range(11):
            r, c = divmod(16768 + 11 * i + slot, 256)
            rows[c, slot].append(i)
            if 66 <= r <= 76 and c == 0:
                assert i * 11 + slot == 256 * r - 16768
    assert len(rows) == 11 * 256
    for indices in rows.values():
        assert len(indices) == 4 and len({i % 256 for i in indices}) == 1
    slots = defaultdict(list)
    for x in range(110):
        for h in range(16):
            for plane in range(8):
                k = 15808 + 128 * x + 16 * (h // 2) + 2 * plane + h % 2
                b, c = divmod(k, 1024)
                if x < 60 or 66 <= x <= 108:
                    used[b - 15].add(x)
                if b in {15, 29} and x == 109:
                    continue
                for d in range(3):
                    j = (3 * c + d) % 512
                    slots[j, d].append((b, x, h))
    assert all(used)
    eligible = Counter()
    for j in range(512):
        mask = set(range(16, 23)) | set(range(24, 29))
        if any(x >= 60 for d in range(3) for b, x, h in slots[j, d] if b == 22):
            mask.remove(22)
        for planes in [(0, 1), (2,)]:
            cells = []
            for d in planes:
                for b, x, h in slots[j, d]:
                    if b not in mask:
                        continue
                    assert x < 60 or 66 <= x <= 108
                    cells.append((x if x < 60 else 66 + x % 11, h))
            assert len(set(cells)) == len(cells) == len(mask) * 2 * len(planes)
        eligible[len(mask)] += 1
    assert eligible == {11: 192, 12: 320}
    print(
        "forward assignment from each canonical slot, opening witnesses and split counts",
        sorted(eligible.items()),
    )


def last():
    columns = []
    for u in range(256):
        low = 2048 * (u - 128)
        high = low + 2047
        if (low < 50688 and high >= 2816) or (high >= 116224 and low < 67 * 2048):
            continue
        if any(u == 8 * r + t for r in range(27) for t in range(8)) and u >= 16:
            columns.append(u)
    diffs = []
    for a in range(10):
        retained = [j for j in columns if not (0 <= j - 64 * a <= 52)]
        diffs.append(len(retained) - 78 + (11 if a < 3 else 0))
    assert diffs == [61, 45, 69, 66] + [87] * 6
    slopes = 2 ** (32 * 512 + 4 * 7926)
    mass = 20 * slopes * F(1, 2 ** ((32 * 45 - 64) * 36) - 2 ** ((32 * 45 - 64) * 35))
    assert mass * 2**1443 < 1
    assert 5 * 2**349 < Q**11
    print("independent terminal test", diffs, "rank cutoff", 35)


if __name__ == "__main__":
    hybrid()
    intervals()
    early_count()
    forward()
    last()
