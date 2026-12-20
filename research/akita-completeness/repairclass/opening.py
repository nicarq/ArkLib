from collections import Counter, defaultdict
from fractions import Fraction
from math import comb

Q = 2**32 - 99
K = 296


def early():
    assert all(6 * c + 5 < 1280 for c in range(213))
    assert 6 * 213 < 1280 <= 6 * 213 + 5
    risks = []
    for f in (0, *range(2, 9)):
        for t in range(f, f + 3):
            if f == 0 and t != 2:
                continue
            e = f + (t - f + 1) // 2
            d = 2813 if f else 2558
            both = Q**128 * 16 ** (1024 * t + d)
            single = 2 * Q**64 * 256 ** (512 * t + d)
            risks.append(Fraction(10 * (both + single), Q ** (1024 * e)))
    assert max(risks) < Fraction(1, 2**2050)
    print("nonzero first-five cases", len(risks), "below 2^-2050")


def windows():
    labels = {}
    for r in range(98, 109):
        row = [i for i in range(1024) if 256 * r <= 16768 + 11 * i <= 256 * r + 245]
        assert row == list(range(row[0], row[-1] + 1))
        labels[r] = row
        assert 12288 + 32 * r - 15 * 1024 == 16 * (4 + 2 * (r - 98))
    assert 12288 + 32 * 109 - 15 * 1024 == 16 * 26
    all_ids = [i for row in labels.values() for i in row]
    assert len(all_ids) == len(set(all_ids)) == 246
    assert (min(all_ids), max(all_ids)) == (757, 1011)
    by_residue = Counter(i % 128 for i in all_ids)
    assert max(by_residue.values()) == 2
    residual = []
    for a in range(10):
        local = {(64 * a + j) // 11 for j in range(4, 26)}
        assert len(local) <= 3 and max(local) < 59
        omitted = sum(by_residue[k] for k in local)
        omitted += sum(sorted(by_residue[k] for k in range(59, 128))[-8:])
        residual.append(len(all_ids) - omitted)
    assert min(residual) == 224
    print("usable labels by physical output", *residual)
    return labels


def bundles(labels):
    sizes = Counter()
    for row, images in labels.items():
        native = [(i, b) for i in images for b in range(8)]
        count = (len(native) + 4) // 5
        assert 16 * count <= 2 * K
        for t in range(0, len(native), 5):
            block = native[t : t + 5]
            taps = defaultdict(list)
            for i, b in block:
                for d in range(11):
                    j, tap = divmod(88 * i + 11 * b + d, 8)
                    h = 16768 + j - 256 * row
                    assert 0 <= h < 256
                    taps[tap].append((h, d))
            assert len(taps) == 8
            for group in taps.values():
                positions = [h for h, _ in group]
                assert len(group) <= 7
                assert positions == list(range(positions[0], positions[-1] + 1))
                assert sum(d == 10 for _, d in group) <= 1
            sizes[len(block)] += 1
    print("bundle counts per lane and subindex", sorted(sizes.items()))


def central(radix):
    degree = K * (radix - 1)
    return sum(
        (-1) ** j * comb(2 * K, j) * comb(2 * K - 1 + degree - radix * j, 2 * K - 1)
        for j in range(degree // radix + 1)
    )


def costs():
    c4, c8 = central(4), central(8)
    moment = Fraction(c8**10 * c4, Q ** (2 * K - 1))
    assert Fraction(1, 2**46) < moment < Fraction(1, 2**45)
    assert Q < 4 * 8**10
    assert 7 * K < Q
    weights = Fraction(8 ** (2 * K), c8)
    bad = Fraction(250 * 7 * 8 * (14 * K + 1), Q**4) * weights**6
    bad += Fraction(8, Q**4)
    assert bad < Fraction(1, 2**59)
    surplus = (224 - 47) * 2048
    assert surplus == 362496
    bits = 45 * surplus // (2 * K) - 11 * 16 * 8
    assert bits == 26146
    d = 2047 + 511 + 255
    candidates = Q**128 * 16**d + 2 * Q**64 * 256**d
    assert candidates < 2**24554
    lists = Fraction(10 * candidates, 2**bits)
    assert lists < Fraction(1, 2**1588)
    charges = [
        (24, 19450),
        (5, 382),
        (40, 129),
        (40, 130),
        (1, 4596),
        (1, 14290),
        (1, 347),
        (10, 256),
    ]
    raw = sum(Fraction(n, 2**b) for n, b in charges) + Fraction(1, 2**2050)
    assert Fraction(251, 250) * (raw + Fraction(1, 2**128)) < Fraction(1, 2**123)
    assert Fraction(251, 250) * (raw + bad + lists) < Fraction(1, 2**59)
    print("moment and point margins", 45, 59)
    print("pivots, atom bits, list bits", surplus, bits, 24554)
    print("selected total below 2^-59")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    early()
    bundles(windows())
    costs()
