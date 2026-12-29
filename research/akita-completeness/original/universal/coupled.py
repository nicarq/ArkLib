from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, pairwise
from math import comb, factorial, isqrt, log2
from pathlib import Path

import tiltedsource as t
from dyadic import blocks, cost

assert __debug__
ROOT = Path(t.__file__).resolve().parent
Q0 = 2**32 - 99
RHO = Q(2**32, Q0)
STEP = Q(20087, 20000)
RATE = Q(434057, 10**8)
A = 5170
B = 9632
H = 1024
FLOOR = Q(36, 100)
POWER = 27
TYPES = (9, 10)
U = (Q(816, 1000), Q(18336, 10000))
CAP = (0, 9101, 13803, 18251, 22393)
TRIALS = ((0, 0), (84, 6960), (124, 12720), (90, 12000), (72, 12208))
SCALE = 1 << 768
PRICE = 1 << 128
EXP = 1 << 160


def up(x, y):
    return -(-x // y)


def rounded(x):
    return up(x.numerator * PRICE, x.denominator)


def root(a, n, k):
    x = a.numerator**n * SCALE**k
    y = a.denominator**n
    lo = 0
    hi = 1 << max(1, 2 + (x.bit_length() - y.bit_length()) // k)
    assert hi**k * y >= x
    while hi > lo + 1:
        z = (lo + hi) // 2
        if z**k * y < x:
            lo = z
        else:
            hi = z
    return hi


def exp_bounds():
    x = STEP - 1
    lo = x - x**2 / 2 + x**3 / 3 - x**4 / 4
    assert lo + x**5 / 5 < RATE and lo > 0
    high = [EXP]
    low = [EXP]
    for _ in range(180000):
        high.append(up(high[-1] * STEP.numerator, STEP.denominator))
        low.append(low[-1] * STEP.numerator // STEP.denominator)
    return lo, low, high


LOWER_RATE, LOW, HIGH = exp_bounds()


@cache
def plane(q):
    if not q:
        return up(HIGH[14336 - A] * SCALE, EXP)
    a, b = q.numerator, q.denominator
    z = Q(up(root(STEP, a, b), SCALE // PRICE), PRICE)
    assert z**b >= STEP**a

    def mg(w):
        return Q(rounded(sum(z ** (w * x * x) for x in range(-8, 8)) / 16), PRICE)

    y = RHO**128 * mg(1) ** 32 * mg(2) ** 96
    return max(SCALE, up(root(y, b, a) * EXP, LOW[A]))


def grid(h, q):
    w = SCALE
    for i, c in enumerate(h, 1):
        if c:
            w = up(w * plane(q * i) ** c, SCALE**c)
    return w


@cache
def adjusted(k):
    m = {}
    for i in range(1, 193):
        terms = []
        for w in blocks:
            single = t.grid(w, k)
            a = single[i] if i % 2 == 0 else isqrt(single[i - 1] * single[i + 1]) + 1
            terms.append((a, cost(4, w)))
        m[i] = []
        for v in blocks:
            j = t.grid(v, 2 * k)[i]
            total = sum(min(2 * j, a << i) * (SCALE >> (i + b)) for a, b in terms)
            m[i].append(min(j * (SCALE >> i), total))
    return m


@cache
def late(m, v):
    return root(Q(1, 1 << cost(m, v)), 4, m)


def moments(k, h):
    prior = grid(h, Q(1))
    rows = []
    for m in (4, 6, 8, 10, 12):
        q = Q(m, m - 4) if m > 4 else Q(0)
        rows.append([up(grid(h, q) * late(m, v), SCALE) for v in blocks])
    discount = [min(prior, *col) for col in zip(*rows, strict=True)]
    return [prior] + [
        up(1001 * sum(x * a for x, a in zip(cols, discount, strict=True)), 1000 * SCALE)
        for cols in adjusted(k).values()
    ]


def taylor(mom, grade, start):
    lower = upper = Q(1)
    bound = Q(mom[0], SCALE)
    value = Q(1)
    for i in range(1, grade + 1):
        value *= LOWER_RATE * start / i
        lower += value
        upper *= RATE / i
        bound += upper * Q(mom[i], SCALE)
    ratio = Q(HIGH[start], EXP) / lower
    assert grade % 2 == 0 and ratio >= 1
    return bound * ratio


def upper_layers(mom, start, cap):
    logs = [(log2(a), i) for i, a in enumerate(mom) if a and not i % 2]
    tot = 0
    for left in range(start + 1, cap + 1, 16):
        y = log2(left)
        right = min(cap, left + 15)
        i = min(logs, key=lambda p: p[0] - p[1] * y)[1]
        tot += up(mom[i], left**i) * (HIGH[right] - LOW[left - 1])
    return Q(tot, SCALE * EXP)


@cache
def estimate(k, h):
    mom = moments(k, h)
    grade, start = TRIALS[k]
    v = taylor(mom, grade, start) + upper_layers(mom, start, CAP[k])
    return Q(rounded(v), PRICE)


def regions():
    raw = tuple(range(160, 230))
    opening = tuple(i for i in range(120, 140) if i % 10 >= 4)
    assert len(raw + opening) == 82
    t2 = {z: [i for i in raw + opening if (30 + i) % 64 == z] for z in range(64)}
    assert all(160 + (z + 2) % 64 in t2[z] for z in range(64))
    for z, v in t2.items():
        assert {i % 10 for i in v} and len({i % 10 for i in v}) == len(v)
        assert all((3312 + 8 * i) % 512 == 8 * z for i in v)
    return t2


def profiles(n, tiles, t2):
    total = Counter()
    for size in range(1, n + 1):
        for selection in combinations(tiles, size):
            bands = Counter((i < 160, i % 10) for z in selection for i in t2[z])
            for split in combinations(range(1, n), size - 1):
                count = factorial(n)
                h = [0] * 4
                heavy = 0
                for z, (a, b) in zip(selection, pairwise((0, *split, n)), strict=True):
                    count *= comb(tiles[z], b - a)
                    heavy += (b - a) * (z < 10)
                    for i in t2[z]:
                        h[bands[i < 160, i % 10] - 1] += b - a
                if count:
                    total[heavy, tuple(h)] += count
    s = sum(tiles.values())
    assert sum(total.values()) == comb(s, n) * factorial(n)
    return total


def price(n):
    def peak(path, d):
        rows = [tuple(map(int, s.split())) for s in path.read_text().splitlines()]
        assert rows[-1][1] == 512 * 10**9
        c = 0
        for i, (v, p) in enumerate(rows):
            assert v == i * 50 and (not i or p >= rows[i - 1][1])
            if Q(p, 10**9) <= FLOOR * U[n - 9]:
                continue
            assert v > 0
            w = B + (n - 2 - d) * A + H - (v - 49)
            g = Q(HIGH[w], EXP) if w >= 0 else Q(EXP, LOW[-w])
            c = max(c, rounded(g * (Q(p, 10**9) / U[n - 9]) ** POWER))
        return Q(c, PRICE)

    ordinary = peak(ROOT / "single.txt", 0)
    empty = peak(ROOT.parent / "l3" / f"direct{n + 2}.txt", 1)
    assert empty < ordinary
    return ordinary


def sample():
    assert 432 * U[0] + 80 * U[1] == Q(4992, 10)
    z = Q(1)
    delta = Q(24, 1000)
    threshold = Q(5, 4)
    for k in range(1, 5):
        w = 1 - (4 - k) * delta
        h = delta / (w - delta)
        for y in (threshold, 1 + (1 - FLOOR) / h):
            cost = y * max(FLOOR, 1 - h * (y - 1)) ** (k - 1)
            assert Q(6, 1000) * cost**POWER > 1
        z *= w * (1 - h * (threshold - 1)) ** (POWER * (k - 1))
    assert z > Q(31, 100)
    return Q(31, 100)


def sums():
    prices = tuple(price(n) for n in TYPES)
    print("activation", [log2(x) for x in prices], flush=True)
    assert RHO**6144 < Q(1001, 1000)
    t2 = regions()
    total = [5 * FLOOR ** (4 * POWER)] + [Q(0)] * 4
    for a, b in t.COHORTS:
        tiles = Counter((3 * i % 512) // 8 for i in range(a, b))
        den = sum(U[int(z < 10)] * v for z, v in tiles.items())
        for z in tiles:
            assert Q(6, 1000) <= U[int(z < 10)] / den <= Q(24, 1000)
        for k in range(1, 5):
            for (i, h), m in profiles(k, tiles, t2).items():
                w = m * (U[0] / den) ** (k - i) * (U[1] / den) ** i
                c = prices[0] ** (k - i) * prices[1] ** i
                total[k] += (
                    comb(4, k) * w * FLOOR ** ((4 - k) * POWER) * c * estimate(k, h)
                )
        print("cohort", a, [round(log2(x), 3) for x in total], flush=True)
    return total


def caps():
    loss = Q(0)
    for k in range(1, 5):
        mm = t.paired(k, 4, 4)
        assert any(
            mm[i] << t.CUT[k] <= t.SCALE * (CAP[k] + 1) ** i for i in range(2, 193, 2)
        )
        loss += sum(Q(comb(b - a, k), 1 << t.CUT[k]) for a, b in t.COHORTS)
    assert loss < Q(1, 2**142)
    return loss


def joint_cost(values, shift):
    return values[0] + sum(
        v * Q(HIGH[k * (shift[k] - H)], EXP) for k, v in enumerate(values) if k
    )


def singletons():
    t2 = regions()
    for d, bound, numerator in ((1, 11000, 1038), (2, 18450, 1025)):
        step = Q(numerator, 1000)

        def mu(w, step=step):
            return Q(
                rounded(sum(step ** (w * j * j) for j in range(-8, 8)) / 16), PRICE
            )

        mgf = mu(1) ** 32 * mu(2) ** 96 * RHO**128
        assert mgf**d * 2**157 <= step**bound
        assert B + CAP[1] + bound + (10 - 2 - d) * A + 3750 <= 72000
    assert {len(v) for v in t2.values()} == {1, 2}


def check():
    assert plane(Q(1)) == SCALE
    singletons()
    z = sample()
    loss = (
        caps() + Q(512, 2**157) + Q(49, 100000 * 2**136) + Q(1, 2**168) + Q(1, 2**1490)
    )
    values = sums()
    assert sum(values) < Q(1, 2**150)
    for shift, claim in (
        ((0, H, H, H, H), Q(12, 1000)),
        ((0, 4200, 2600, 1850, 1400), Q(1, 2)),
    ):
        cost_units = (loss + joint_cost(values, shift) / z) * 2**136
        print("upper in units 2^-136", shift, float(cost_units), flush=True)
        assert cost_units < claim
    assert (loss + 3000 * sum(values) / z) * 2**136 < Q(603, 1000)


if __name__ == "__main__":
    check()
