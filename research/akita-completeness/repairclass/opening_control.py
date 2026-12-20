from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product


def grid_counts(radix, half):
    n = 2 * half
    values = [1]
    for s in range(1, n * (radix - 1) + 1):
        numerator = sum(
            ((n + 1) * i - s) * values[s - i] for i in range(1, min(radix, s + 1))
        )
        v, r = divmod(numerator, s)
        assert r == 0 and v >= 0
        values.append(v)
    assert values == values[::-1]
    assert sum(values) == radix**n
    assert values[: len(values) // 2] == sorted(values[: len(values) // 2])
    return max(values)


def top_law():
    q = 4294967197
    span = 8**10
    start = -4 * ((span - 1) // 7)
    end = start + span
    assert end == 3 * ((span - 1) // 7) + 1
    lower = -(q // 2)
    cuts = {start, end}
    for top in range(-4, 5):
        cuts.update(
            x for x in (lower - top * span, lower + q - top * span) if start <= x < end
        )
    counts = Counter()
    for l, r in zip(sorted(cuts), sorted(cuts)[1:]):
        options = [t for t in range(-4, 5) if lower <= l + t * span < lower + q]
        assert options == list(range(options[0], options[-1] + 1))
        assert len(options) <= 4
        counts[tuple(options)] += r - l
    assert set().union(*counts) == {-2, -1, 0, 1, 2}
    assert sum(len(u) * n for u, n in counts.items()) == q
    print("conditional top supports", sorted(counts.items()))


def physical():
    touched = defaultdict(list)
    for position in range(98 * 256, 109 * 256):
        raw, u = divmod(position - 16768, 11)
        for tap in range(8):
            group, digit = divmod(8 * u + tap, 11)
            touched[raw].append((position // 256, position % 256, tap, group, digit))
    slots = defaultdict(list)
    for raw, addresses in touched.items():
        if len(addresses) == 88 and len({r for r, *_ in addresses}) == 1:
            for row, col, tap, group, digit in addresses:
                slots[row].append((raw, group, digit, tap, col))
    count = 0
    for values in slots.values():
        assert values == sorted(values)
        assert len(values) <= 37 * 55
        count += len(values) // 88
        for begin in range(0, len(values), 55):
            block = values[begin : begin + 55]
            for tap in range(8):
                seen = [(c, d) for _, _, d, t, c in block if t == tap]
                assert max(c for c, _ in seen) - min(c for c, _ in seen) < 7
                assert len({c for c, _ in seen}) == len(seen)
                assert sum(d == 10 for _, d in seen) <= 1
                assert 0 <= min(c for c, _ in seen) and max(c for c, _ in seen) < 256
            for _, _, _, tap, _ in block:
                for native in range(256):
                    lane_group, lane = divmod(native, 16)
                    entry, digit_lane = divmod(256 * tap + native, 16)
                    assert entry == 16 * tap + lane_group and digit_lane == lane
    assert count == 246 and len(slots) == 11
    raw_counts = Counter(i % 128 for v in slots.values() for i, _, _, _, _ in v[::88])
    assert sum(raw_counts.values()) - sum(sorted(raw_counts.values())[-11:]) >= 224
    print("all slot, tap and lane maps", 246 * 2048 * 11)


def toy():
    q = 17
    pool = []
    for x in range(-8, 9):
        y = x
        lower = []
        for _ in range(2):
            d = (y + 1) % 3 - 1
            lower.append(d)
            y = (y - d) // 3
        pool.append((*lower, y))
    assert {top for _, _, top in pool} == {-1, 0, 1}
    assert max(Counter(row[:2] for row in pool).values()) == 2
    grid = Counter(a + b - c - d for a, b, c, d in product(range(3), repeat=4))
    top = max(
        Counter(a + b - c - d for a, b, c, d in product(range(2), repeat=4)).values()
    )
    entries = Counter(
        tuple(a + b - c - d for a, b, c, d in zip(*rows))
        for rows in product(pool, repeat=4)
    )
    assert sum(entries.values()) == q**4
    assert max(entries.values()) > grid[0] ** 2
    for (a, b, _), weight in entries.items():
        assert weight <= grid[a] * grid[b] * top

    def upper(w):
        return sum(
            grid[a] * grid[b] * top
            for a, b, c in product(range(-4, 5), repeat=3)
            if (w[0] * a + w[1] * b + w[2] * c) % q == 0
        )

    checked = 0
    for w in ((1, 2, 3), (2, 2, 2), (0, 5, 1), (0, 0, 0)):
        left = Counter()
        right = Counter()
        for (a, b, c), weight in entries.items():
            left[((w[0] * a + w[2] * c) % q, w[1] * b % q)] += weight
            right[(-w[1] * b % q, -(w[0] * a + w[2] * c) % q)] += weight
        counted = sum(v * right[key] for key, v in left.items())
        assert 0 < counted <= upper(w) ** 2
        checked += 1
    print("toy tuples, differences and two-word tests", q**4, len(entries), checked)


def costs():
    q, k = 4294967197, 296
    low, top = grid_counts(8, k), grid_counts(4, k)
    assert low**10 * top * (2**45) < q**591
    per_window = Fraction((14 * k + 1) * 8 * 8 ** (12 * k), q**4 * low**6)
    point = 1750 * per_window + Fraction(8, q**4)
    assert Fraction(1, 2**60) < point < Fraction(3, 4 * 2**59)
    assert (246 - 2 * 11) * 2048 - 2 * 47 * 1024 == 362496
    assert 45 * 362496 > 592 * (26146 + 1408)
    assert 26146 - 24554 - 4 == 1588
    assert Fraction(251, 250) * (point + Fraction(1, 2**120)) < Fraction(1, 2**59)
    print("coefficient, point and surplus bounds passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    top_law()
    physical()
    toy()
    costs()
