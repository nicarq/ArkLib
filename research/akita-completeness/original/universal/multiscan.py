from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial

assert __debug__
Q0 = 2**32 - 99
BINS = [(0, 64), (64, 192), (192, 320), (320, 448), (448, 512)]


def offsets(t):
    return [
        ((256 * t + j - 16768) // 11, (256 * t + j - 16768) % 11) for j in range(256)
    ]


def geometry():
    for t in range(68, 105):
        a, b = offsets(t), offsets(t + 4)
        left = {x for x, _ in a}
        right = {x for x, _ in b}
        assert left.isdisjoint(right) and len(left | right) <= 50
        windows = [i for i in range(247) if a[i][1] == 0]
        seen = set()
        for i in windows:
            x, y = a[i][0], b[i][0]
            assert a[i : i + 10] == [(x, j) for j in range(10)]
            assert b[i : i + 10] == [(y, 1 + j) for j in range(10)]
            assert {x, y}.isdisjoint(seen)
            seen.update((x, y))
        assert len((left | right) - seen) <= 4
        for i in range(255):
            assert (a[i][0] == a[i + 1][0]) or (b[i][0] == b[i + 1][0])
    for r in range(16, 23):
        start = 4 + 8 * (r - 16)
        assert start + 8 < 65
        assert 1024 * r == 15808 + 128 * start + 64
        assert start + 7 <= 59


def test(m, side, t, r):
    pivots = (6, 1)[:m]
    assert t not in pivots and (m == 2 or t == (6, 1)[m])
    v = [0] * 8
    for a, c in [(a, c) for a in (0, 1) for c in pivots] + [(1 - side, t)]:
        start = 8 * (c + a)
        for x in range(start, start + 8):
            i = (1 - 2 * side) * (x // 11 - r) % 4 + (side ^ a) * 4
            v[i] += 3
    start = 8 * (side + t)
    p = sum(3 - int(x % 11 == 10) for x in range(start, start + 8) if x // 11 == r)
    assert p > 0
    return p, v


def reflection():
    cases = [(6, 5, 6, 5), (1, 1, 1, 2), (2, 2, 7, 6)]
    for m, (t, r, u, s) in enumerate(cases):
        p, v = test(m, 0, t, r)
        h, w = test(m, 1, u, s)
        loss = h * v[0] + p * w[0] + sum(min(h * v[i], p * w[i]) for i in range(1, 8))
        value = Q(p * h - loss, p + h)
        assert value == [Q(7, 3), Q(12, 7), Q(3)][m]
        print("pivots", m, "price", value)
    assert Q(2**32, Q0) ** 256 < 2


def ranks():
    assert Q0**1024 > 2**32767
    for q in range(16, 101):
        for h in range(2, (q + 6) // 8 + 1):
            f = h + 1
            assert f <= 14
            assert 4 + f + 1 <= 19
            for r in range((q + 1) // 2 - 4, 51):
                assert r >= 4
                w = r + f + 1
                assert w < 3 * (r - 1)
                assert w < 3 * (r - 2) + 6
                assert w < 10 * (r - 3)
            for a in range((q - 8 + 1) // 2, 51):
                assert 32767 * a - 6144 * (2 * a + 2 + f) > 16000
            if q <= 50:
                assert 32767 * (q - 4) - 6144 * (q + f) > 16000
    for a in range(2, 51):
        assert 32767 * a - 6144 * (a + 3) > 16000
    for h in range(2, 56):
        for s in range(1, 7):
            d = 8 * h - s - 1
            assert 32767 * h - 4096 * (d + s) > 4000
            for k in range(d + 1):
                assert 4 * 1024 * k + 8 * 512 * (d - k) == 4096 * d
    assert 4096 * 15 + 2049 + 2000 < 32767 * 2
    assert 8192 * 7 + 4096 + 2000 < 32767 * 2


def accounting():
    cost = 2 * (Q(260, 2**187) + Q(1, 2**255)) + Q(4, 2**16000) + Q(2 * 64, 2**2000)
    union = 5 * 4 * 4 * 8**6 * cost
    print("rank price in units of 2^-136", float(union * 2**136))
    assert union < Q(1, 2**153)
    for gamma, budget in [(8, 5319), (7, 4597)]:
        step = Q(10061, 10000)
        lo = Q(1)
        hi = step
        for _ in range(64):
            mid = (lo + hi) / 2
            if mid**8 < step**gamma:
                lo = mid
            else:
                hi = mid
        assert hi**8 >= step**gamma

        def mean(w, slope=hi):
            s = sum(slope ** (w * i * i) for i in range(-8, 8)) / 16
            return Q(-(-(s.numerator << 80) // s.denominator), 2**80)

        assert mean(1) ** 32 * mean(2) ** 96 * Q(2**32, Q0) ** 128 < step**budget


def labels(rows):
    return [[(30 + 10 * r + b) % 64 for r in rows] for b in range(4, 10)]


def coverage():
    groups = labels(range(16, 23))
    assert len(set.union(*map(set, groups))) == 40
    assert (
        min(
            len(set.union(*map(set, labels(s)))) for s in combinations(range(16, 23), 4)
        )
        == 22
    )
    income = [Q(0)] * 9
    for a, b in BINS:
        cols = [3 * p % 512 for p in range(a, b)]
        counts = {t: sum(j // 8 == t for j in cols) for t in {j // 8 for j in cols}}
        u = {t: 48 if t < 10 else 20 for t in counts}
        den = sum(u[t] * counts[t] for t in counts)
        weights = [0] * 9
        for n in range(1, 5):
            for tile in combinations(counts, n):
                for split in combinations((1, 2, 3), n - 1):
                    cuts = (0, *split, 4)
                    take = {t: cuts[i + 1] - cuts[i] for i, t in enumerate(tile)}
                    mult = factorial(4)
                    for t, v in take.items():
                        mult *= comb(counts[t], v) * u[t] ** v
                    if not mult:
                        continue
                    charge = sum(max(take.get(t, 0) for t in g) for g in groups)
                    weights[charge] += mult
        assert 0 < sum(weights) < den**4
        for j, w in enumerate(weights):
            income[j] += Q(w, den**4)
    total = sum(income)
    print("weighted covered", [float(v / total) for v in income])
    print("average", float(sum(j * v for j, v in enumerate(income)) / total))


if __name__ == "__main__":
    geometry()
    reflection()
    ranks()
    accounting()
    coverage()
