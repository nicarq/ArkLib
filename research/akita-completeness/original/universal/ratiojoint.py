from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations, product

from linecomplete import ETA, TOP, C, D, grid, mask, ready, shift, slot
from sixcolumns import patterns as supports
from sixcolumns import price

assert __debug__


def patterns(i=0, free=2):
    if i == 7:
        yield ()
        return
    for value in range(free + 1):
        for tail in patterns(i + 1, max(free, value + 1)):
            yield (value,) + tail


STATES = tuple(x for x in patterns() if len(set(x) - {0}) >= 2)
SUPPORTS = tuple(mask(i for i, y in enumerate(x) if y > 1) for x in STATES)
G = grid("012", "1234", "345")
SEEDS = (grid("012", "23", "34"), grid("01", "12", "234"), grid("01", "123", "34"))


@cache
def permits(H, j):
    K = tuple(k for k in H if k != j)
    narrow = sum(
        1 << w for w in range(128) if not w & mask(H) or len(H) == 4 and w & mask(K)
    )
    broad = 0
    for u, x in enumerate(STATES):
        if not (narrow >> SUPPORTS[u]) & 1:
            continue
        directions = {x[k] for k in K} - {0}
        if not x[j] or x[j] in directions or len(directions) >= 2:
            broad |= 1 << u
    return narrow, broad


@cache
def tests(i):
    out = []
    for size in (3, 4):
        for H in combinations(range(7), size):
            for j in H:
                if not ready(i, tuple(k for k in H if k != j)):
                    continue
                narrow, broad = permits(H, j)
                for y in {x // 11 for x in slot(i, j)}:
                    costs = Counter()
                    bits = 0
                    for a, k in product(range(3), H):
                        for x in slot(a, k):
                            if (a, x // 11) == (i, y):
                                bits += 3 - int(x % 11 == 10)
                            if (a, k) != (i, j):
                                costs[a, (x // 11 - y) % 8] += (
                                    TOP if x % 11 == 10 else 3 * C
                                )
                    out.append((narrow, broad, bits, costs))
    return out


@cache
def options(groups, i):
    store = {}
    for narrow, broad, bits, costs in tests(i):
        price = sum(g for u, g in costs.items() if u not in groups)
        if price >= bits * C:
            continue
        a, b = store.get((price, bits), (0, 0))
        store[price, bits] = (a | narrow, b | broad)
    return [(g, p, a, b) for (g, p), (a, b) in store.items()]


def apply(limits, entries):
    seen = 0
    for cap, available in sorted(entries):
        if cap >= C:
            break
        live = available & ~seen
        seen |= available
        while live:
            bit = live & -live
            j = bit.bit_length() - 1
            limits[j] = min(limits[j], cap)
            live -= bit


@cache
def gains(groups, target, a, b):
    i, j = target
    assert target not in groups
    data = options(shift(groups, -j), i)
    base = [C] * 128
    apply(base, (((a + g) // p, q) for g, p, q, _ in data))
    out = [base[w] for w in SUPPORTS]
    apply(out, (((b + g) // p, r) for g, p, _, r in data))
    return out


def ranks(groups, a, b):
    best = [0] * len(STATES)
    for d in (-1, 1):
        missing = shift(groups, d) - groups
        assert len(missing) == 3
        for order in permutations(sorted(missing)):
            current = groups
            values = []
            for t in order:
                values.append(gains(current, t, a, b))
                current = current | {t}
            for j, (x, y, z) in enumerate(zip(*values)):
                if x + y + z < C:
                    best[j] = max(best[j], D - x - y - z)
    return best


def route(w, h, s, t):
    d = h - 6 * C
    if not w & 7 and 17 * (d - t) >= 5000:
        return "left triple"
    if not w & 56 and 27 * (d - t) - 16 * C >= 2800:
        return "right triple"
    l = w & 15
    if l in (1, 2, 4) and {1: 12 * (d - s), 2: 8 * d, 4: 11 * d}[l] >= 2800:
        return "one marker"
    if l.bit_count() >= 2 and 32 * d - 15 * C - 20 * t >= 6800:
        return "two markers"
    raise AssertionError((w, h, s, t))


def check_band(a, b):
    direct = [ranks(seed, a, b) for seed in SEEDS]
    h = ranks(G, a, b)
    s = gains(G - {(1, 1)}, (1, 1), a, b)
    t = gains(G - {(1, 4)}, (1, 4), a, b)
    counts = Counter()
    for i, w in enumerate(SUPPORTS):
        if any(x[i] > 7 * C for x in direct):
            label = "direct"
        else:
            label = route(w, h[i], s[i], t[i])
        counts[label] += 1
    gains.cache_clear()
    print((a, b), sorted(counts.items()))


def prices():
    low = sum(Q(8 - abs(i), 8) ** 2 for i in range(-7, 8))
    top = sum(min(Q(5 - abs(i), 4), Q(1)) ** 2 for i in range(-4, 5))
    assert top < low == Q(43, 8)
    simple = 12 * (5 * ETA / 4) ** D * Q(2 ** (34 * C), 8 ** (14 * C))
    ties = ETA ** (2 * D) * 8**C * max(low**D / 2**6800, Q(1, 2**2800))
    assert Q(13, 8) ** C * (ties + simple + ETA**D / 2 ** (19 * C // 9)) < Q(1, 2**356)
    assert Q(133, 128) ** C * (
        ETA**D * 2 ** (7 * C) / 2**5000 + simple + ETA**C / 2 ** (14 * C // 9)
    ) < Q(1, 2**356)
    assert ETA**D / 2**2800 + simple + ETA**C / 2 ** (3 * C // 2) < Q(1, 2**356)
    for gap, start in ((2, 0), (2, 2), (4, 0)):
        for family in supports():
            if min(map(len, family)) > 1:
                shifted = [tuple(x + start for x in f) for f in family]
                assert max(price(gap, a, b) for a, b in product(shifted, repeat=2)) >= 1
    assert ETA**C / 2**166 < Q(1, 2**165)
    assert ETA ** (D + 9 * C) < Q(1001, 1000)
    packet = Q(1, 2**4700)
    pair = 642 * Q(1, 2**255) + 6 * Q(1, 2**5300)
    pivot = 6 * packet + 4 * ETA**C / 2 ** (4 * C // 5)
    loss = 3 * (pair + 2 * packet) + Q(1, 2**174) + 2 * pivot + Q(1, 2**5300)
    assert Q(1, 2**159) + 66 * 96 * loss < Q(1, 2**158)


if __name__ == "__main__":
    assert len(STATES) == 16752
    prices()
    bands = [(236, 166), (296, 95), (320, 35), (332, 11)]
    for a in range(332):
        b = min(a, 331 - a)
        assert any(a <= x and b <= y for x, y in bands)
    for x, y in bands:
        check_band(x, y)
