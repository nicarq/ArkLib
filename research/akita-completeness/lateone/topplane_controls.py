from collections import defaultdict
from itertools import product

import topplane
from controls import linear_slots
from rankone import ALL, INTERIORS


def plane(raw):
    return divmod(raw, 11)


def support():
    q = 2**32 - 99
    for x in (-(q // 2), -1, 0, 1, q // 2):
        v = x
        digits = []
        for _ in range(11):
            a = (v + 4) % 8 - 4
            digits.append(a)
            v = (v - a) // 8
        assert v == 0 and sum(r * 8**j for j, r in enumerate(digits)) == x
        assert -2 <= digits[10] <= 2
    assert 256 * 8**8 == 2**32
    assert 4 * 8**8 == 2**26
    top = {}
    for phase in range(11):
        groups = [plane(phase * 8 + i) for i in range(8)]
        top[phase] = any(d == 10 for _, d in groups)
        assert top[phase] == topplane.contains_top(phase)
        for k in range(4):
            a, b = groups[k], groups[k + 4]
            assert a[0] % 4 != b[0] % 4 or a[0] == b[0] and a[1] != b[1]
    assert sum(top.values()) == 8
    for start in range(1024):
        positions = [(start + i) % 1024 for i in range(256)]
        assert len({i % 256 for i in positions}) == 256
    print("all 11 phases and 1024 projected cyclic starts checked")


def losses():
    counts = defaultdict(int)
    for block in range(24, 29):
        labels = linear_slots(ALL, block)
        top = {}
        for row in INTERIORS:
            base = 8 * block - 124 + row
            top[row] = set()
            for col in range(256):
                start = ((base * 256 + col) - 16768) * 8
                if (start + 8) // 11 > start // 11:
                    top[row].add(col)
        for i, j in product(INTERIORS, repeat=2):
            if i == j:
                continue
            missing = sum(
                not (part[i] & (top[j] - top[i])) for part in labels if i in part
            )
            assert missing == topplane.loss(block, i, j)
            counts[missing] += 1
    print("uncontrolled labels per ordered pair", sorted(counts.items()))


if __name__ == "__main__":
    support()
    losses()
