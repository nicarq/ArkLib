from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import ceil, comb, factorial, isqrt

from split import DENSITY, full, measure, norms, positions, q

control = full.control


@cache
def cumulants(i, split):
    counts = control.half_values if split else control.distribution_values
    prices = q.P[i]
    raw = [F(1)]
    cumulant = [F()]
    for k in range(1, 7):
        raw.append(
            F(sum(n * (p + split) ** k for n, p in zip(counts, prices)), sum(counts))
        )
        cumulant.append(
            raw[k]
            - sum(comb(k - 1, j - 1) * cumulant[j] * raw[k - j] for j in range(1, k))
        )
    return cumulant


def group(cells, split):
    c = [sum(cumulants(i, split)[k] for i in cells) for k in range(7)]
    mean = c[1]
    c[1] = 0
    moments = [F(1)]
    for k in range(1, 7):
        moments.append(
            sum(comb(k - 1, j - 1) * c[j] * moments[k - j] for j in range(1, k + 1))
        )
    result = mean, isqrt(ceil(c[2])) + 1, moments
    assert result == measure(tuple(sorted(cells)), split)
    return result


def guard(cells, b, split, credit):
    both = credit and b in (0, 1, 2, 3, 4, 5, 10, 11)
    v = [F(1)] + [F()] * 24
    for i, count in Counter(cells).items():
        if split and not credit:
            pairs = [
                (p + 1 - q.stats(0)[0], n)
                for p, n in zip(q.P[i], control.half_values)
                if n
            ]
            site = [
                F(ceil(abs(F(sum(n * p**k for p, n in pairs), 16**64))), factorial(k))
                for k in range(25)
            ]
            for _ in range(count):
                v = control.times(v, site)
        else:
            kind = 2 if split or both else int(credit)
            v = control.times(v, control.power((i, kind), count * (1 + both)))
    return {
        k: F(control.integer_upper(DENSITY * v[k] * factorial(k), k), 1 + both)
        for k in range(2, 25, 2)
    }


def check(n):
    groups = [[] for _ in range(39)]
    for j in range(2400):
        b, r = divmod(j, 80)
        col = (j + 240) % 512
        groups[b if b < 29 else 29 + r // 8].append(
            sum(col >= k for k in (80, 240, 272))
        )
    stats = [group(g, 29 <= b < 29 + n) for b, g in enumerate(groups)]
    mu = sum(z[0] for z in stats)
    weight = sum(z[1] for z in stats)
    gap = 512 * 10**9 - F(3, 5) * mu
    value = F()
    for _, w, moments in stats:
        v = F()
        for k in range(6, 0, -1):
            v = (v + (5 if k == 6 else 1) * moments[k]) * F(3 * weight, 5 * w) / gap
        value += F(w, weight) * (mu + F(5, 3) * 512 * 10**9 * v)
    fee = value * F(37, 25000) * F(200, 199) * DENSITY / gap
    print("split, groups and fee in 10^-15", n, len(groups), ceil(fee * 10**15))
    for credit in (False, True):
        terms = [guard(g, b, 29 <= b < 29 + n, credit) for b, g in enumerate(groups)]
        levels = {k: F(3, 5) * sum(m[k] for m in terms) / q.G for k in terms[0]}
        assert levels == norms(n, credit)
        control.guard(levels)
    for kind in ("pairs", "triple"):
        labels = Counter()
        for j in range(8 * n):
            mid, high = [
                next(a for a in range(512) if (3 * a + d) % 512 == j) for d in (1, 2)
            ]
            counts = list(full.shape(high))
            counts[6] += 2
            if mid >= 448:
                counts[6] += 1
                counts[5] -= 1
            pairs = [12, 2, 2, 2, 2, 2] if kind == "pairs" else [13, 3, 3, 3]
            pairs += [1] if mid >= 448 else [1, 1] if high >= 448 else [2]
            labels[tuple(counts), tuple(pairs), mid >= 448] += 1
        assert labels == positions(n, kind)
    print("both guards and affected columns matched", 8 * n)


if __name__ == "__main__":
    control.distribution_values = control.distribution(128)
    control.half_values = control.distribution(64)
    for count in (0, 1, 4):
        check(count)
