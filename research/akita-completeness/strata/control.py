from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd
from pathlib import Path

Q = 4294967197


def shifts():
    for length in (88, 176):
        orbit = set()
        x = 0
        while x not in orbit:
            orbit.add(x)
            x = (x + 256) % length
        assert len(orbit) == 11 and gcd(length, 11) == 11
        offsets = Counter()
        for c in range(length):
            for plane in range(8 * c, 8 * c + 8):
                offsets[plane // 11, c] += 1
        for j in range(8 * length // 11):
            occupied = {c for i, c in offsets if i == j}
            affected = occupied | {(i - 11) % length for i in occupied}
            assert len(occupied) <= 3 and len(affected) < len(orbit)
            assert not any(
                {(a + b) % length for b in orbit} <= affected for a in affected
            )
    for phase in range(64):
        lead = [[0] * 235 for _ in range(12)]
        for i in range(288):
            row, column = divmod(16768 + 11 * i, 256)
            if 65 <= row <= 76 and column < 235:
                lead[row - 65][column] = 1 - 2 * (i % 64 == phase)
        assert all(any(col) for col in lead)
        covered = {c % 88 for c in range(224) if all(v[c] == v[c + 11] for v in lead)}
        assert covered == set(range(88))
        assert {sum(v[c] != 0 for v in lead[1:]) for c in range(235)} == {1}
        assert all(any(v[:128]) for v in lead[1:]) and not any(lead[0][:128])
    fresh = defaultdict(list)
    for i in range(128, 1024):
        coords = {divmod((i * 11 + t) // 8, 256) for t in range(11)}
        rows = {r for r, c in coords}
        if len(rows) == 1 and max(c for r, c in coords) < 235:
            fresh[rows.pop()].append(i)
    seen = []
    for prefix in range(128, 1024):
        for row in range(5):
            if (11 * prefix - 1) // 8 < row * 256 + 186:
                seen.append(sum(i >= prefix for i in fresh[row]))
    assert min(seen) >= 34
    print("cycle leading vectors, 64 phases, fresh lower bound", min(seen))


def suffix():
    rows = defaultdict(list)
    for i in range(1024):
        hits = [divmod(16768 + i * 11 + d, 256) for d in range(11)]
        if hits[0][0] == hits[-1][0]:
            rows[hits[0][0]].append(i)
    assert min(len(rows[r]) for r in range(66, 109)) == 22
    assert all(rows[r] for r in range(65, 110))
    cuts = Counter()
    for i in range(128, 1024):
        r, c = divmod(16768 + 11 * i, 256)
        if r == 109:
            cuts["last partial"] += 1
        elif not c:
            cuts["row boundary"] += 1
        elif len([x for x in rows[r] if x >= i]) < 2:
            assert c >= 235
            cuts["short"] += 1
        else:
            cuts["long"] += 1
    assert cuts == {"long": 808, "short": 73, "row boundary": 4, "last partial": 11}
    print("suffix cases", sorted(cuts.items()))


def anchor_sets(lo, h):
    found = defaultdict(set)
    for b in range(6, 10):
        hits = Counter()
        for t in range(64 * b + lo, 64 * b + 63):
            j, d = divmod(t, 3)
            if d:
                continue
            for r in range(65, 109):
                i, u = divmod(256 * r + j - 16768, 11)
                if i >= 0 and j >= u:
                    hits[i] += 1
        for i, n in hits.items():
            if n >= h:
                found[b].add(i)
    return dict(found)


def bank():
    assert list(map(len, anchor_sets(32, 8).values())) == [24, 28, 24, 24]
    wide = anchor_sets(4, 9)
    minimum = 1024
    banks = Counter()
    for k in range(1024, 64, -1):
        end = min(1152 - k, 1024)
        grid = [i % 128 % k for i in range(end)] + list(range(128, k))
        assert len(grid) == 1024
        d = 1152 - k
        edge = d % 128 if k > 128 else 0
        first = 67 if 59 < edge <= 66 else 59
        nr = 8 if k > 128 else 1
        repeated = min(nr, sum(h < end for h in range(first, 1024, 128)))
        if k <= 128:
            repeated = 8
        bank_labels = {grid[j] for j in range(1024) if first <= j % 128 < first + 8}
        assert len(bank_labels) == 8 * (9 - repeated)
        banks[9 - repeated] += 1
        for h in [*range(59), *range(first, first + 8)]:
            assert len({grid[h + 128 * j] for j in range(repeated)}) == 1
        for a in range(10):
            taps = {t // 88 for t in range(8 * (64 * a + 4), 8 * (64 * a + 64))}
            used = {grid[h + 128 * v] for v in range(8) for h in taps}
            for indices in wide.values():
                n = sum(
                    i % 128 < 59 and grid[i] not in used | bank_labels for i in indices
                )
                minimum = min(minimum, n)
    assert minimum == 12 and sum(banks.values()) == 960
    print("bank sizes and minimum anchors", sorted(banks.items()), minimum)


def channels():
    data = {}
    for r in range(109):
        for t in range(16):
            for d in range(8):
                pos = 15808 + 128 * r + 16 * (t // 2) + 2 * d + t % 2
                data[divmod(pos, 1024)] = (r, t)
    assert len(data) == 128 * 109
    for b in range(15, 30):
        seen = Counter(slot for (n, j), slot in data.items() if n == b)
        r, t = (0, 0) if b == 15 else (66, 0) if b == 23 else (8 * b - 124, 8)
        assert all(seen[r, h] == 8 for h in range(t, t + 8))
    targets = {((3 * v + d) % 512, d): v for v in range(512) for d in range(3)}
    assert len(targets) == 1536
    counts = Counter()
    for j in range(512):
        v = [targets[j, d] for d in range(3)]
        for split in (True, False):
            picked = set(range(16, 29))
            if split:
                picked.remove(23)
                if any(x >= 448 for x in v):
                    picked.remove(22)
            counts[len(picked)] += 1
            used = []
            for x in v:
                cells = set()
                for b in picked:
                    for t in (x, x + 512):
                        r, word = data[b, t]
                        assert not split or not 60 <= r <= 65
                        while r >= 77:
                            r -= 11
                        cells.add((r, word))
                assert len(cells) == 2 * len(picked)
                used.append(cells)
            assert used[0].isdisjoint(used[1])
    assert counts == {11: 192, 12: 320, 13: 512}
    print("new block counts", sorted(counts.items()), "opening witnesses", 15)


def quotient():
    index = 128 * 2048
    unknown = set()
    for n, observed in [
        (256 * 11, True),
        (2048 * 11, False),
        (8 * 256 * 11, True),
        (256 * 11, False),
        (2048 * 32, True),
        (256 * 32, False),
        (128 * 22, False),
        (256 * 32, False),
        (64 * 22, False),
    ]:
        if not observed:
            unknown.update(range(index // 2048, (index + n - 1) // 2048 + 1))
        index += n
    assert len(unknown) == 25 and max(unknown) == 194
    for a in range(10):
        good = [
            x
            for x in range(256)
            if not 0 <= x - 64 * a < 53 and x >= 16 and x not in unknown
        ]
        free = sum(x < 216 for x in good)
        reserve = 11 if all(x in good for x in range(224, 235)) else 0
        assert free + reserve - 110 >= 23

    def exponent(r):
        return 64 * r + 4 * (6904 - 8 * 23 * r)

    assert 20 * sum(1 << (exponent(r) + 200000) for r in range(42, 257)) < 1 << (
        200000 - 603
    )
    assert 5 * (2**61) < Q**2
    print("unknown columns, smallest rank saving", len(unknown), -exponent(42))


def prices():
    witness = set()
    for c in range(2560):
        row, start = divmod(6 * c, 256)
        if start <= 250 and c % 5 != 4:
            witness.add((row, start))
    counts = []
    for heads in (range(32), range(32, 60)):
        groups = Counter(c for r, c in witness if r in heads)
        counts.append(sum(n - 1 for n in groups.values()))
    assert counts == [949, 815]
    totals = Fraction()
    for signed in (False, True):
        choices = [1] * 60
        for p in range(512):
            r = p * 30 // 256
            for plane in range(5):
                if (p * 30 + plane * 6 + 5) // 256 == r:
                    choices[r] *= (16 if plane == 4 else 128) - signed
        for r, n in enumerate(choices):
            free = 2048 * 3 * (18 + r - signed)
            margin = (n**2048).bit_length() - 1 - free
            totals += Fraction(4 * Q**312 * (64 if signed else 1), 2 ** (margin - 100))
    assert 127 ** (16 * 815) > 2**91000
    assert totals + Fraction(1, 2**80000) < Fraction(1, 2**41114)
    cycle = 2 * 64 * Fraction(Q**56, (16 * 127**4 - 99) ** 64) + Fraction(10, Q**8)
    assert cycle + Fraction(1, 2**41114) < Fraction(1, 2**246)
    print("table fractions verified by raw polynomial index", counts)
    source = Path(__file__).resolve().parents[1]
    lines = (source / "carriedcost/verify.log").read_text().splitlines()
    for case, direct, response in [("all", 2202980, 27), ("split", 2844177, 5506)]:
        assert (
            f"even False mode {case} exhaustion {direct} response {response}" in lines
        )
    print("matched both carried charges")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions.")
    shifts()
    suffix()
    bank()
    channels()
    quotient()
    prices()
