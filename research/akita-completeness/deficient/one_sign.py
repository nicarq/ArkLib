from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product

q = 2**32 - 99
roots = (983270775, q - 983270775)
assert all((s * s + 1) % q == 0 for s in roots)


@cache
def gap(r, touched):
    h = 4 * 8**r
    period = 2 * h

    def flip(k):
        return F(2 * min(k % period, (-k) % period), period)

    def bound(l, root):
        w = 8**l
        k = root * w % q
        actual = F((q - k) * flip(k) + k * flip(k - q), q)
        loss = F(period + 2 * h + 4 * w, q)
        if r < 9:
            loss += F(1, 8) + F(2 * h, q)
        if l in touched:
            loss += F(1, 4)
        elif any(i > l for i in touched):
            loss += F(2 * w, 8 ** min(i for i in touched if i > l))
        return actual - loss

    candidates = []
    for l in range(11):
        a, b = [bound(l, s) for s in roots]
        assert a == b
        candidates.append(a)
    return max(candidates)


def active(mask, g):
    return tuple(i for i in range(11) if mask & (1 << ((11 * g + i) // 8)))


def runs(mask, g):
    return [
        [i for i in range(11) if (11 * g + i) // 8 == j]
        for j in range(11)
        if mask & (1 << j)
    ]


def certificate(mask):
    digits = [active(mask, g) for g in range(8)]
    positions = [runs(mask, g) for g in range(8)]
    for g in range(8):
        other = len(digits[g ^ 4])
        if other < 4 and any(len(run) > other for run in positions[g]):
            return F(8**10, q), "record"
    best = F(1)
    chosen = 0
    for groups in range(1, 5):
        bounds = []
        for a in range(4):
            best_gap = F(0)
            for g in (a, a + 4):
                for run in positions[g]:
                    if len(run) <= groups:
                        continue
                    opts = []
                    for residue in range(4):
                        steps = [
                            gap(i, digits[g ^ 4]) for i in run[:-1] if i % 4 == residue
                        ]
                        if steps:
                            opts.append(max(steps))
                    if len(opts) >= groups:
                        best_gap = max(best_gap, sorted(opts, reverse=True)[groups - 1])
            if best_gap > 0:
                bounds.append(1 - best_gap / 4)
        if len(bounds) < groups:
            continue
        candidate = F(1)
        for b in sorted(bounds)[:groups]:
            candidate *= b
        if candidate < best:
            best = candidate
            chosen = groups
    assert chosen > 0
    return best, chosen


def check_small_rectangles():
    for r in range(4):
        period = 8 ** (r + 1)
        for shift in (0, 1, period // 3, period // 2, period - 1):
            carry = lambda x, period=period: 2 * (x % period) >= period
            flips = sum(carry(x) != carry(x + shift) for x in range(period))
            assert flips == 2 * min(shift, period - shift)
    for s in roots:
        assert all((s * pow(s, -1, q) * 8**l) % q == 8**l for l in range(11))
    for n in range(2, 6):
        for cuts in product(range(n + 1), repeat=3):
            if sum(cuts) != n:
                continue
            seq = [j for j, c in enumerate(cuts) for _ in range(c)]
            pairs = min(n // 2, n - max(cuts))
            assert all(seq[j] != seq[j + n - pairs] for j in range(pairs))
    print("carry counts, opposite signs and small matchings checked")


if __name__ == "__main__":
    check_small_rectangles()
    certs = [(certificate(mask), mask) for mask in range(1, 2048)]
    print("certificates", len(certs), Counter(chosen for ((_, chosen), _) in certs))
    worst, mask = max((val, mask) for ((val, _), mask) in certs)
    print("largest probability bound per family", worst, "mask", mask)
    assert worst**256 * 2**137 < 1
    print("all one-sign relation probabilities below 2^-137")
