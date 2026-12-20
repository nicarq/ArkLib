import itertools
from collections import Counter


def paths():
    digits = set(range(-4, 4))
    for carry in (0, 1):
        pairs = []
        for positive in digits:
            negative = (carry - positive + 4) % 8 - 4
            new = (carry - positive - negative) // 8
            assert new in (0, 1)
            pairs.append((positive, negative))
        assert {v for _, v in pairs} == digits
    q = 2**32 - 99
    for original in itertools.chain(range(-2048, 2049), [-q // 2 + 1, q // 2]):
        x, y = original, -original
        c = 0
        for _ in range(11):
            a, b = (x + 4) % 8 - 4, (y + 4) % 8 - 4
            x, y = (x - a) // 8, (y - b) // 8
            assert c - a - b in (0, 8)
            c = (c - a - b) // 8
        assert x == y == c == 0
    print(
        "both digit orientations invert, centered extremes and all local carries checked"
    )


def physical():
    for block in range(6, 10):
        for band in range(10):
            addresses = [64 * band + k for k in range(64)]
            if block >= 8:
                addresses = [k for k in addresses if k >= 33]
                groups = Counter(v // 11 for v in addresses)
                kept = (
                    sorted(h for h in groups if groups[h] == 11)[:3]
                    if band
                    else (3, 4, 5)
                )
                addresses = [v for v in addresses if v // 11 in kept]
                assert all(v * 2048 >= 8 * 256 * 32 for v in addresses)
            edge_sets = []
            for r in range(76, 65, -1):
                edges = set()
                for j in range(256):
                    target = 3 * j + 64 * (band - block)
                    if target in addresses:
                        index, slot = divmod(r * 256 + j - 16768, 11)
                        assert 0 <= index < 1024
                        edges.add((target % 11, slot))
                edge_sets.append(edges)
            allowed = set()
            for edges in edge_sets:
                for start in itertools.combinations(range(11), 3):
                    available = set(start)
                    while True:
                        new = available | {v for u, v in edges if u in available}
                        if new == available:
                            break
                        available = new
                    if len(available) == 11:
                        allowed.update(start)
            assert len(allowed) == 11
    print("all 40 geometries allow every initial big column as a seed")


def nonlinear():
    placement = []
    for length, names in [
        (256 * 11, ["constant"]),
        (2048 * 11, ["A"]),
        (256 * 11, ["h" + str(i) for i in range(9)]),
    ]:
        for name in names:
            placement.extend([name] * length)
    assert len(placement) == 50688
    for b in (6, 7):
        in_block = Counter()
        readable = Counter()
        for k, name in enumerate(placement):
            left = 3 * (128 + k // 2048)
            if left // 64 == b:
                readable[name] += 1
            if b in range(left // 64, (left + 2) // 64 + 1):
                in_block[name] += 1
        missing = sum(
            255 for name in in_block if readable[name] != placement.count(name)
        )
        assert missing == 255 * (b - 6)
        print("block", b, "high coordinates omitted", missing)
    hits = Counter()
    reads = {7: set(), 8: set()}
    for band in range(8):
        for index in range(256):
            for bit in range(32):
                k = 50688 + band * 256 + index + bit * 2048
                left = 3 * (128 + k // 2048)
                for shift in range(3):
                    reads[(left + shift) // 64].add((bit, band))
                if left // 64 == 7:
                    hits[band, index] += 1
    assert len(hits) == 2048 and Counter(hits.values()) == {18: 1536, 19: 512}
    assert reads[7] == set(itertools.product(range(18), range(8))) | {
        (18, h) for h in range(2)
    }
    assert reads[8] == set(itertools.product(range(18, 32), range(8))) | {
        (17, h) for h in range(2, 8)
    }
    for n in [0, 1, 2**31, 2**32 - 100]:
        residue = n % 2**18
        assert ((2**32 - 100) - residue) // 2**18 + 1 <= 2**14
    print("plane-first B bits in 7 and 8 verified on all 65,536 placements")


def adaptive_toy():
    q = 5
    for salt in range(q):
        completions = Counter()
        for v in itertools.product(range(q), repeat=4):
            if (v[0] + 2 * v[1] + v[2] + 4 * v[3]) % q:
                continue
            observed = []
            for i in range(6):
                t = (salt + sum((k + 1) * y for k, y in enumerate(observed))) % q
                y = sum((t**k + i) * x for k, x in enumerate(v)) % q
                if y > 2:
                    break
                observed.append(y)
            else:
                completions[tuple(observed)] += 1
        assert len(completions) <= 3**3
    print("adaptive linear list over a small field obeys constrained budget")


def inequalities():
    q = 2**32 - 99
    assert (q - 1) ** 10000 > 2**319999
    for d in range(1493, 2047 + 7 * 255 + 1):
        for active in (1, 2):
            log_num = (
                active * 64 * 32 + 8 * (1024 + d)
                if active == 1
                else 128 * 32 + 4 * (2048 + d)
            )
            exponent = log_num + 2 - 31
            assert (exponent + 4000) * 10000 < 319999 * d
            assert (exponent + 128 + 32 * 255 + 14 * (d - 255)) * 10000 < 319999 * d
    maximum = max(128 * 32 + 4 * (2048 + 1492), 1 + 64 * 32 + 8 * (1024 + 1492))
    assert (2 * (maximum + 1) + 20992 + 250) * 10000 < 2050 * 319999
    assert (4 * 15**16 + 88) * 2**63 * 101 < q**4 * 100
    print("all rank ranges, both active-factor prices and point bound pass")


if __name__ == "__main__":
    paths()
    physical()
    nonlinear()
    adaptive_toy()
    inequalities()
