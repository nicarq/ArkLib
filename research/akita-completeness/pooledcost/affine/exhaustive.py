from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product

from capacities import loss, need
from edge_shift import strengthened
from wraps import laws


def canonical(values):
    masses = [
        Fraction(values[i], sum(values.values()))
        for i in range(min(values), max(values) + 1, 8)
    ]
    while not masses[0]:
        masses.pop(0)
    while not masses[-1]:
        masses.pop()
    return min(tuple(masses), tuple(masses[::-1]))


def trimmed(values):
    return canonical(Counter({8 * j: p for j, p in enumerate(values)}))


def exhaustive(q):
    m = q // 2
    words = range(-m, m + 1)
    hist = [defaultdict(Counter), defaultdict(Counter)]
    for a, b, c in product(words, repeat=3):
        d = (a + b - c + m) % q - m
        wrap = (a + b - c - d) // q
        prefix = ()
        for counts in hist:
            digits = tuple((x + 4) % 8 - 4 for x in (a, b, c, d))
            counts[wrap, prefix][digits[0] + digits[1] - digits[2] - digits[3]] += 1
            prefix += digits
            a, b, c, d = ((x + 4) // 8 for x in (a, b, c, d))
    for j, counts in enumerate(hist):
        empirical = {canonical(v) for v in counts.values()}
        symbolic = {trimmed(v) for v in laws(j, q)}
        assert empirical == symbolic
        print(
            "toy q, level, exact samples, prefixes, distributions",
            q,
            j,
            q**3,
            len(counts),
            len(empirical),
        )


def budget():
    values = [0]
    spent = 0
    for n in range(1, 45):
        gain = int(loss(n) * 8000)
        assert gain == loss(n) * 8000
        cap = 0 if n < 2 else max(0, 2618 - 2720007 // gain) // 10
        price = min(cap, 114 + max(0, cap - 128), 228)
        spent += price
        for h in (14, 15):
            for k in range(7):
                worst = price - 114 * k - 4 * (h - 14) - 1
                if worst >= 0:
                    rank = 3057 - 32 * h - 10 * (128 * k + worst)
                    assert n >= 2 and rank >= need(n, 85)
                    assert rank * gain >= 2720008
        updated = [10**9] * (len(values) + 6)
        for units, d in enumerate(values):
            for extra in range(7):
                updated[units + extra] = min(
                    updated[units + extra], d + max(0, cap - 128 * extra)
                )
        values = updated
    assert spent == 9429
    assert min(values[:65]) - 2047 - 64 == 22
    print(
        "independent knapsack, cost, minimum-extra, margin", spent, min(values[:65]), 22
    )


def all_targets():
    count = 0
    for delta in range(9):
        for block in range(12):
            for index in range(1, 11):
                bits = 85 if block == 6 and delta == 8 and index <= 2 else 143
                assert strengthened(block, delta, False, bits, index)[0] > 0
                count += 1
    print("checked block-deficit-target cases", count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions")
    exhaustive(31)
    exhaustive(61)
    budget()
    all_targets()
