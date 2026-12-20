from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb


def forward():
    ids = [-1] * 16768
    planes = Counter()
    for image in range(1024):
        for group in range(8):
            for digit in range(11):
                tap = 88 * image + 11 * group + digit
                if tap % 8 == 0:
                    ids.append(image)
                row, col = divmod(16768 + tap // 8, 256)
                for start in (16, 224):
                    if col >= start:
                        planes[start, row] += 2 + (digit < 10)
    assert len(ids) == 28032
    for start, expected in ((16, 5585), (224, 744)):
        assert min(planes[start, j] for j in range(66, 109)) == expected
        rows = [set(ids[j * 256 + start : (j + 1) * 256]) for j in range(65, 109)]
        assert sum(map(len, rows)) == len(set.union(*rows))
    for block in range(6, 10):
        strips = {4: set(), 32: set()}
        for pos in range(64 * block, 64 * block + 64):
            j, plane = divmod(pos, 3)
            if plane or pos + 1 >= 64 * (block + 1):
                continue
            for offset, positions in strips.items():
                if pos % 64 >= offset:
                    positions.add(j)
        rich = set()
        for start, width in ((4, 9), (32, 8)):
            for row in range(109):
                counts = Counter(ids[256 * row + j] for j in strips[start])
                rich.update(i for i, n in counts.items() if i >= 0 and n >= width)
        auxiliary = set(range(59, 128)) - {i % 128 for i in rich}
        survivors = []
        for a in range(10):
            clean = set()
            for i in rich:
                first = 11 * (i % 128)
                if first + 10 < 64 * a + 4 or first >= 64 * (a + 1):
                    clean.add(i)
            survivors.append(len(clean))
        assert min(survivors) == (48, 52, 52, 48)[block - 6]
        assert len(auxiliary) == (62, 61, 61, 61)[block - 6]
        print("response witnesses", block, *survivors)
    print("disjoint native rows and high digit counts passed")


def suffix():
    source = ["initial"] * (15808 * 128)
    source.extend(["T1"] * (110 * 8 * 2048))
    source.extend(["consistency"] * (512 * 8))
    source.extend(["A"] * (2048 * 8))
    for b in range(4):
        source.extend([b] * (256 * 8))
    source.extend(["D"] * (256 * 8))
    for width, y, h in ((128, 1024, 256), (64, 128, 128)):
        source.extend(["bits"] * ((y + h) * 32))
        source.extend(["high"] * (2 * width * 8))
    assert len(source) == 3908608
    labels = source[29 * 1024 * 128 :]
    assert [i for i, tag in enumerate(labels) if tag == 3] == list(
        range(25 * 2048, 26 * 2048)
    )
    assert 52 * 2048 < len(labels) <= 53 * 2048
    unseen = set()
    start = 128 * 2048
    for first, last in ((2816, 25344), (47872, 50688), (116224, 136832)):
        unseen.update((start + k) // 2048 for k in range(first, last))
    assert len(unseen) == 25
    for a, needed in enumerate((130, 114, 128, 146, 167, 167, 167, 167, 167, 167)):
        slots = Counter()
        for i in range(82, 109):
            for native in range(8):
                at = (i - 82) * 8 + native
                if at < 16 or at in unseen or 0 <= at - 64 * a < 53:
                    continue
                slots[i] += 1
        trials = [sum(slots.values()) - slots[i] for i in range(82, 109)]
        assert min(trials) == needed
    print("last quotient and 270 omission checks passed")


def costs():
    q = 2**32 - 99
    rank_loss = 2808 * 2 ** (47 * 32768) / Fraction(2 ** (512 * (5585 - 24 * 107)))
    rank_loss += Fraction(4 * comb(43, 23), 2 ** (23 * 256 * 264 - 47 * 32768))
    assert rank_loss < Fraction(1, 2**4596)
    penalties = [32 * 23 * r - 4 * 6904 for r in range(37, 257)]
    assert penalties[0] < 0 < penalties[1]
    excess = sum(Fraction(1, 2**cost) for cost in penalties[1:])
    assert 10 * 2 * excess < Fraction(1, 2**347)
    assert q**16 * 4 > 2**512
    assert q**2048 > 2**65535
    for d, h in ((2813, 9), (2558, 8)):
        bits = max(4096 + 4 * d, 2049 + 8 * d) + 1
        assert 2 * bits + 3 * 256 * (88 - 8 * h) + 260 < 32 * 2048 - 1
    print("signed rank and comparison costs passed")


def adaptive():
    field = range(2)
    words = list(product(field, repeat=4))
    directions = ((1, 1, 0, 0), (0, 0, 1, 1))
    frequencies = {(0, 0, 0, 0), *directions}
    characters = [y for y in product(field, repeat=2) if any(y)]
    sums = Counter()
    worst = fixed = 0

    def dot(u, v):
        return sum(a * b for a, b in zip(u, v)) % 2

    enc = [[(a ^ (b & c)), b, c, d] for a, b, c, d in words]
    assert len(set(map(tuple, enc))) == 16
    for s, t in product(words, repeat=2):
        labels = [(dot(v, s), dot(v, t)) for v in enc]
        bound = 0
        for b, y in product(frequencies, characters):
            value = sum(
                1 - 2 * (dot(x, b) ^ dot(y, label)) for x, label in zip(words, labels)
            )
            bound += value**2
            sums[b, y] += value**2
        variations = []
        for b, side in product(directions, field):
            counts = Counter(
                label for x, label in zip(words, labels) if dot(x, b) == side
            )
            numerator = sum(
                abs(counts[label] - 2) for label in product(field, repeat=2)
            )
            assert 4 * numerator**2 <= 2 * bound
            variations.append(numerator)
        worst += max(variations)
        fixed += variations[0]
    assert len(sums) == 9 and set(sums.values()) == {256 * 16}
    assert fixed < worst
    print(
        "vector comparison over 256 seeds", Fraction(fixed, 4096), Fraction(worst, 4096)
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    forward()
    suffix()
    costs()
    adaptive()
