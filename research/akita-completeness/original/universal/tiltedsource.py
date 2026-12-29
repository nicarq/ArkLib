import json
import sys
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import ceil, comb, isqrt, log2
from pathlib import Path

import dyadic
from dyadic import blocks, cell, cost, mul
from fromsource import lazy
from orderprice import counts as plane_counts

assert __debug__
ROOT = Path(dyadic.__file__).resolve().parents[1]
STEP = Q(10061, 10000)
SHIFT = 4816
ADJUST = 5111
SAVING = 243
EXP = Q(60815, 10**7)
COHORTS = [(0, 64), (64, 192), (192, 320), (320, 448), (448, 512)]
PRICE = Q(5, 1 << 470)
FLOOR = Q(41, 100) ** 34
GOAL = (0, 156, 154, 152, 149)
CUT = (0, 157, 161, 165, 168)
SCALE = 1 << 768
POW = 1 << 128
TOP = 320000


def up(x, y):
    return -(-x // y)


def powers():
    lo = [POW]
    hi = [POW]
    for _ in range(TOP):
        lo.append(lo[-1] * STEP.numerator // STEP.denominator)
        hi.append(up(hi[-1] * STEP.numerator, STEP.denominator))
    return lo, hi


LOW, HIGH = powers()


def check_prices():
    assert 1 + EXP + EXP**2 / 2 + EXP**3 / 6 > STEP
    for n, u in [(9, Q(4, 5)), (10, Q(48, 25))]:
        rows = (ROOT / "l3" / f"direct{n + 2}.txt").read_text().splitlines()
        prev = 0
        for i, row in enumerate(rows):
            j, p = map(int, row.split())
            assert j == 50 * i and p >= prev
            v = j - 49 - (n - 9) * SHIFT
            x = Q(p, 10**9) / u
            if x > Q(41, 100):
                a = min(v, v * 7 // 8 + 1204 + ADJUST) if n == 10 else v
                assert v > 0 and x**34 * POW <= PRICE * LOW[a]
            if v <= 62150:
                assert x <= 4
            prev = p
        assert prev == 512 * 10**9


@cache
def grid(r, n):
    one = cell(*blocks[r])
    return one if n == 1 else mul(grid(r, n - 1), one)


@cache
def mixed(r, a, b):
    if not b:
        return grid(r, a)
    if not a:
        return tuple(v * 7**i for i, v in enumerate(grid(r, b)))
    one = tuple(v << (3 * i) for i, v in enumerate(grid(r, a)))
    return mul(one, mixed(r, 0, b))


def mass(m, r):
    if not m:
        return int(r == 384) * SCALE
    assert cost(m, r) <= 768
    return SCALE >> cost(m, r)


@cache
def absolute(r, n, b, k):
    a = mixed(r, n - b, b)
    if k % 2 == 0:
        return a[k]
    return isqrt(a[k - 1] * a[k + 1]) + 1


@cache
def paired(n, l, e, b=0):
    z = {}
    for k in range(1, 193):
        c = 0
        for r in blocks:
            q = mass(l, r)
            if not q:
                continue
            a = mixed(r, 2 * (n - b), 2 * b)[k]
            bound = sum(
                2 * mass(e, s) * min(a, absolute(s, n, b, k) << (k - 1)) for s in blocks
            )
            c += q * min(a * SCALE, bound)
        d = 4 if b else 1
        z[k] = up(1001 * c, 1000 * SCALE * (1 << (d * k)))
    return z


@cache
def raw(m, r):
    if not m:
        return SCALE
    assert m >= 8 and m % 2 == 0
    p = max(lazy(m // 2), Q(1, 1 << cost(m, 256))) * (1 << 48)
    v = up(SCALE * p.numerator, p.denominator)
    assert cost(m, 128) + cost(2, r - 256) <= 768 and cost(2, r - 128) <= 768
    v += SCALE >> (cost(m, 128) + cost(2, r - 256))
    v += SCALE >> cost(2, r - 128)
    return min(SCALE, v)


@cache
def separate(n, counts, m):
    z = {}
    for k in range(2, 193, 2):
        c = 0
        for r in blocks:
            a = grid(r, n)[k]
            b = sum((cost(x - x % 2, r) + cost(x + x % 2, r)) // 2 for x in counts)
            c += up(a * raw(m, r), 1 << b)
        z[k] = up(1001 * c, 1000)
    return z


def cutoff(mom, bits, hi):
    lo = 0
    while hi - lo > 1:
        t = (hi + lo) // 2
        if any((v << bits) <= SCALE * t**k for k, v in mom.items()):
            hi = t
        else:
            lo = t
    return hi


def layer(mom, cap, m, sides, start=0, weighted=False):
    logs = [(log2(v), k) for k, v in mom.items()]
    a = 0
    for left in range(start + 1, cap + 1, 16):
        right = min(left + 15, cap)
        y = left * 8 - 7 if weighted else left
        x = log2(y) - 3 * int(weighted)
        k = min(logs, key=lambda p: p[0] - p[1] * x)[1]
        w = min(SCALE, up((sides * mom[k]) << (3 * k * int(weighted)), y**k))
        a += w * (HIGH[m * right] - LOW[m * (left - 1)])
    return Q(a, SCALE * POW)


def budget(k, moment, ceiling=100000):
    value = FLOOR ** (4 - k) * PRICE**k * moment * (1 << GOAL[k])
    lo, hi = 0, min(ceiling + 1, TOP // k - 9632)
    while hi - lo > 1:
        b = (lo + hi) // 2
        if value * HIGH[k * (9632 + b)] <= POW:
            lo = b
        else:
            hi = b
    assert lo > 0 and value * HIGH[k * (9632 + lo)] <= POW
    return lo


def even(mom):
    return {k: m for k, m in mom.items() if k % 2 == 0}


def taylor(mom, cap, order, start, weighted=False):
    assert order % 2 == 0 and 0 <= start <= cap
    if not order:
        return 1 + layer(even(mom), cap, 1, 1)
    a = p = b = h = Q(1)
    for k in range(1, order + 1):
        p *= EXP / k
        a += p * mom[k] / SCALE
        h *= EXP * start / k
        b += h
    t = EXP * start
    assert t < order + 1
    ratio = 1 + h * t / ((order + 1 - t) * b)
    return a * ratio + layer(even(mom), cap, 1, 1, start, weighted)


def certify(mom, bits, limit):
    use = even(mom)
    cap = cutoff(use, bits, limit + 1) - 1
    assert cap == limit or any(
        (v << bits) <= SCALE * (cap + 1) ** k for k, v in use.items()
    )
    return cap


def check_pair(l, e):
    mom = even(paired(1, l, e))
    cap = certify(mom, 153, 19040)
    bounds = [1 + layer(mom, cap, k, 1) for k in range(1, 5)]
    limits = [budget(k, x) for k, x in enumerate(bounds, start=1)]
    print("eight", l, e, cap, limits, flush=True)
    return limits


def check_joint(l, e):
    choices = [(108, 7300), (130, 10900), (122, 12500), (106, 13100)]
    if l + e == 6:
        choices = [(108, 7300), (124, 10800), (98, 11100), (0, 0)]
    if l + e == 4:
        choices = [(112, 7600), (94, 9200), (78, 9900), (0, 0)]
    bounds = [Q(1)]
    caps = []
    for k, (order, start) in enumerate(choices, start=1):
        mom = paired(k, l, e)
        cap = certify(mom, CUT[k], 19040 * k)
        caps.append(cap)
        m = taylor(mom, cap, order, start)
        if (l, e) == (4, 4):
            for b in range(1, k + 1):
                subcap = caps[k - b - 1] if k > b else 0
                height = up(7 * cap + subcap, 8)
                z = taylor(paired(k, l, e, b), height, order, start, True)
                m = max(m, z * HIGH[SAVING * b] / POW)
        bounds.append(m)
    limits = [budget(k, bounds[k]) for k in range(1, 5)]
    print("five", l, e, caps, limits, flush=True)
    return limits, bounds


def check_group(cs, m):
    limits = []
    caps = []
    for k in range(1, 5):
        mom = separate(k, cs, m)
        cap = certify(mom, CUT[k], 19040 * k)
        ceiling = 62150 - 9632 - cap if k == 1 else 100000
        last = 1 + layer(mom, cap, 1, 2)
        limits.append(budget(k, last, ceiling))
        caps.append(cap)
    print("fifteen", cs, m, caps, limits, flush=True)
    return limits


def parts():
    for lo, hi in COHORTS:
        for j in range(3):
            yield [p for p in range(lo, hi) if p // 16 % 3 == j]


def lower(d, t, minimum, heavy, bounded):
    value = Q(1)
    for k in range(1, 5):
        w = 1 - (4 - k) * d
        h = d / (w - d)
        gamma = 1 - h * (t - 1)
        y = 4 if k == 4 and bounded else 1 + Q(59, 100) / h
        for x in (t, y):
            assert x * (1 - h * (x - 1)) ** (k - 1) >= heavy
        value *= w * gamma ** (34 * (k - 1))
    assert minimum * heavy**34 >= 1
    return value


def layout():
    sets = list(parts())
    assert len(sets) == 15
    assert sorted(p for b in sets for p in b) == list(range(512))
    for b in sets:
        u = [48 if 3 * p % 512 < 80 else 20 for p in b]
        assert min(u) * 1000 >= 14 * sum(u)
        assert max(u) * 1000 <= 77 * sum(u)
        for side in (0, 512):
            a = {(p + side - 448) % 1024 // 128 for p in b}
            assert len(a) == 1
            a = a.pop()
            late = list(range(65 + (a - 65) % 8, 109, 8))
            assert len(late) >= 5
            for t in late:
                rows = {(15808 + 128 * t + (p + side - 448) % 128) // 1024 for p in b}
                assert len(rows) == 1
                assert all(
                    (15808 + 128 * t + (p + side - 448) % 128) % 1024 == p + side
                    for p in b
                )
    for lo, hi in COHORTS:
        u = [48 if 3 * p % 512 < 80 else 20 for p in range(lo, hi)]
        assert min(u) * 1000 >= 6 * sum(u)
        assert max(u) * 1000 <= 24 * sum(u)
        for i in range(16, 29):
            assert len({(1024 * i + p - 15808) // 128 for p in range(lo, hi)}) == 1
    for p in range(512):
        for i in range(16, 22):
            t = (1024 * i + p - 15808) // 128
            assert 0 <= t < 56 and (1024 * i + p + 512 - 15808) // 128 == t + 4
        for i in range(24, 29):
            t = (1024 * i + p - 15808) // 128
            assert 68 <= t <= 104 and (1024 * i + p + 512 - 15808) // 128 == t + 4
            assert (256 * 4) % 11 == 1
    return (
        sum(
            Q(sum(comb(b - a, k) for a, b in COHORTS), 1 << CUT[k]) for k in range(1, 5)
        ),
        sum(
            Q(2 * sum(comb(len(b), k) for b in sets), 1 << CUT[k]) for k in range(1, 5)
        ),
    )


def count():
    for side in (0, 512):
        for b in parts():
            h = sorted({(p + side) // 16 for p in b})
            w = len(h)
            assert 1 <= w <= 3
            rows = []
            for i in range(12):
                if (64 * i + h[0]) % 3:
                    continue
                c = [(64 * i + j) // 3 for j in h]
                assert c == list(range(c[0], c[0] + w))
                g = {
                    (j * 256 + c[0] - 16768) // 11
                    for j in range(65, 110)
                    if 0
                    <= (j * 256 + c[0] - 16768) // 11
                    == (j * 256 + c[-1] - 16768) // 11
                    < 1024
                }
                assert len(g) == 48 - 4 * w
                rows.append(g)
            assert sum(map(len, rows)) == len(set.union(*rows)) and len(rows) == 4
            for t in range(65, 109):
                lost = {
                    g
                    for g in range(1024)
                    if (16768 + 11 * g) // 256 == (16778 + 11 * g) // 256 == t
                }
                assert len(lost) >= (11 if t == 65 else 22)
                assert all(len(lost & row) <= 1 for row in rows)
    for size in (5, 6):
        for j in range(size):
            rem = [i for i in range(size) if i != j]
            candidates = [
                {a, b}
                for a, b in combinations(rem, 2)
                if min(2 * (a - b) % 11, 2 * (b - a) % 11) <= 3
            ]
            assert any(x.isdisjoint(y) for x in candidates for y in candidates)
    for missing in range(88):
        for lost in range(5):
            for first in range(1 + int(lost > 0)):
                spare = missing - 22 * lost + 11 * first
                if spare < 0:
                    continue
                late = 5 - lost + first
                active = 36 - lost - spare // 3
                if missing <= 32:
                    assert lost <= 1 and late >= 4 and active >= 20
                assert (
                    late >= 4
                    or (late >= 3 and active >= 20)
                    or (late >= 2 and active >= 22)
                )


def eighth(k, upper):
    lo, hi = POW, HIGH[k] + 1
    target = (HIGH if upper else LOW)[7 * k] * POW**7
    assert lo**8 <= target <= hi**8
    while hi - lo > 1:
        x = (lo + hi) // 2
        if x**8 <= target:
            lo = x
        else:
            hi = x
    return hi if upper else lo


def phi(n, upper):
    def letter(a):
        v = HIGH if upper else LOW
        return sum(
            v[a * d * d] if n == 9 else eighth(a * d * d, upper) for d in range(-8, 8)
        ) / Q(16)

    g = letter(1) ** 32 * letter(2) ** 96 / POW**128
    return Q(ceil(g * POW) if upper else int(g * POW), POW)


def reference(mom, fee):
    residue = []
    independent = []
    for n in (9, 10):
        g = phi(n, True)
        excess = n - 9
        b = (8 - excess) * (1024 - SHIFT * excess) // 8 + (ADJUST - SAVING) * excess
        residual = Q(ceil(g ** (n - 2) * HIGH[b]), POW)
        low = Q(ceil(g**2 * HIGH[(1204 + SAVING) * excess]), POW)
        residue.append(residual)
        independent.append(FLOOR + PRICE * residual * low)
        print("type", n, "reference", float(independent[-1] * 2**38))
        print("bits at R4", log2(float(residual * POW / LOW[38409])))
        ideal = phi(n, False) ** 2 * POW / HIGH[9632 - (1204 + SAVING) * excess]
        assert all(mom[k] < Q(11, 8) * ideal**k for k in range(1, 5))
    total = direct = Q(0)
    for lo, hi in COHORTS:
        count = sum(3 * p % 512 < 80 for p in range(lo, hi))
        q = Q(48 * count, 20 * (hi - lo) + 28 * count)
        g = (1 - q) * residue[0] + q * residue[1]
        direct += ((1 - q) * independent[0] + q * independent[1]) ** 4
        for k in range(5):
            total += (
                comb(4, k)
                * FLOOR ** (4 - k)
                * mom[k]
                * (PRICE * g * HIGH[9632] / POW) ** k
            )
    room = Q(326, 1000) * (Q(992, 1000) / 2**136 - fee)
    print("independent bits", log2(float(room / direct)))
    print("residual bits using proven low", log2(float(room / total)))
    assert direct * 15800 < room and total * 12000 < room


def misses():
    values = [39830, 39453, 38208]
    trials = {k: [Q(1), Q(1)] for k in values}
    for n, size in ((7, 432), (8, 80)):
        w = plane_counts(n, 46000)
        for k in values:
            m = k - 1024 + (n - 7) * SHIFT
            raw = sum(w[: m + 1])
            d = 1 << (512 * n - 128)
            trials[k][0] *= Q(raw // d, POW) ** size
            trials[k][1] *= Q(up(raw, d), POW) ** size
    zones = [(707, 708), (3453, 3454), (273634, 273635)]
    for k, (a, b) in zip(values, zones, strict=True):
        lo, hi = trials[k]
        assert a < 10**6 * (1 - hi) <= 10**6 * (1 - lo) < b
        print("independent singleton", k, float(1 - lo))


def observed(e, tables):
    assert len(e) == 5904
    raw = []
    adjusted = []
    active = []
    for j in range(512):
        v = sum(e[j:5712:512]) + 224 * (80 <= j < 272)
        p = 171 * j % 512
        low = e[3 * p] + e[3 * p + 1536]
        residual = v - low - SHIFT * (j < 80)
        raw.append(residual)
        effective = Q(7 * residual, 8) + ADJUST - SAVING if j < 80 else residual
        adjusted.append(effective)
        table = tables[j < 80]
        t = table[min(len(table) - 1, (v + 49) // 50)]
        active.append(t > (192 if j < 80 else 80) * 4100000)
    return raw, adjusted, active


def profile(groups, score, active):
    a = [sorted((score[j] for j in h if active[j]), reverse=True) for h in groups]
    return [
        max((Q(sum(y[:k]), k) for y in a if len(y) >= k), default=-SHIFT)
        for k in range(1, 5)
    ]


def replay(path):
    from lowcharge import diagnostic

    tables = [
        [int(row.split()[1]) for row in (ROOT / "l3" / t).read_text().splitlines()]
        for t in ("direct11.txt", "direct12.txt")
    ]
    rows = defaultdict(list)
    for line in path.open():
        p, e, *_ = json.loads(line)
        rows[1024 * diagnostic(Path(p))].append(observed(e, tables))
    five = [[3 * p % 512 for p in range(a, b)] for a, b in COHORTS]
    eight = [range(i, 512, 8) for i in range(8)]
    fifteen = [[3 * p % 512 for p in g] for g in parts()]
    tests = [
        ("five", five, [39830, 38865, 38543, 38409]),
        ("adjusted", five, [39830, 38865, 38543, 38409]),
        ("eight", eight, [39453, 37526, 36046, 34746]),
        ("dense", fifteen, [38208, 37473, 37232, 37132]),
        ("broad", fifteen, [38208, 37473, 36066, 34912]),
        ("zero", eight, [21806, 20840, 20519, 20386]),
    ]
    for n, data in sorted(rows.items()):
        print(
            "occupied",
            n,
            "records",
            len(data),
            "active",
            sum(sum(a) for _, _, a in data),
        )
        for name, g, limits in tests:
            if bool(n) == (name == "zero"):
                continue
            for clip in (False, True):
                runs = [
                    profile(
                        g, b if name == "adjusted" else r, a if clip else [True] * 512
                    )
                    for r, b, a in data
                ]
                misses = [
                    sum(y > lim for y in col)
                    for col, lim in zip(zip(*runs), limits, strict=True)
                ]
                passed = sum(
                    all(x <= y for x, y in zip(a, limits, strict=True)) for a in runs
                )
                print(name, "active" if clip else "all", "miss", misses, "pass", passed)
                for q in (Q(1, 2), Q(19, 20), Q(1)):
                    z = [sorted(col)[ceil(q * len(runs)) - 1] for col in zip(*runs)]
                    print(q, *("none" if x == -SHIFT else str(x) for x in z))


def final():
    check_prices()
    joint_penalty, penalty = layout()
    count()
    assert lower(Q(77, 1000), Q(6, 5), Q(14, 1000), Q(114, 100), True) > Q(15, 1000)
    assert lower(Q(24, 1000), Q(119, 100), Q(6, 1000), Q(117, 100), False) > Q(
        326, 1000
    )
    assert Q(2**32, 2**32 - 99) ** 6144 < Q(1001, 1000)
    failure = sum(Q(1, 1 << b) for b in (179, 8191, 4700, 255, 16381)) * 2
    assert 5 * 4 * 4 * failure < Q(1, 1 << 168)
    assert 30 * 2 * 2 * 22 * failure + Q(1, 1 << 30000) < Q(1, 1 << 164)
    a = FLOOR**4 + sum(Q(comb(4, k), 1 << GOAL[k]) for k in range(1, 5))
    main = 8 * a / Q(17, 100) + Q(512, 1 << 153) + Q(1, 1 << 168)
    joint = 5 * a / Q(326, 1000) + joint_penalty + Q(1, 1 << 168)
    overflow = Q(512, 1 << (GOAL[1] + 68 + 64)) / FLOOR**3
    alt = 15 * a / Q(15, 1000) + penalty + Q(1, 1 << 164) + overflow
    print("units", *(float(x * 2**136) for x in (main, joint, alt)), flush=True)
    assert joint * 2**136 < Q(15, 1000)
    assert main * 2**136 < Q(14, 1000) and alt * 2**136 < Q(22, 100)
    for l, e, expected in [
        (4, 4, [39830, 38865, 38543, 38409]),
        (4, 2, [39830, 38865, 38543, 37785]),
        (2, 4, [39830, 38865, 38543, 37785]),
        (2, 2, [39830, 38865, 37613, 36338]),
    ]:
        limits, bounds = check_joint(l, e)
        assert limits == expected
        if (l, e) == (4, 4):
            print("moments", [log2(float(x)) for x in bounds])
            reference(bounds, joint_penalty + Q(1, 1 << 168))
            misses()
    for l, e, expected in [
        (4, 4, [39453, 37526, 36046, 34746]),
        (4, 2, [39453, 37526, 35988, 34495]),
        (2, 4, [39453, 37526, 35988, 34495]),
        (2, 2, [39453, 37526, 35308, 33752]),
        (4, 0, [39453, 33431, 30226, 28647]),
        (0, 4, [38322, 32377, 29183, 27607]),
        (2, 0, [36421, 28172, 25411, 24057]),
        (0, 0, [21806, 20840, 20519, 20386]),
    ]:
        assert check_pair(l, e) == expected
    for cs, m, expected in [
        ((2, 2, 2), 0, [38208, 37473, 37232, 37138]),
        ((2, 2), 20, [38208, 37473, 37232, 37132]),
        ((2, 2), 0, [38208, 37473, 36081, 34927]),
        ((3,), 20, [38208, 37473, 36594, 35542]),
        ((2,), 22, [38208, 37473, 36066, 34912]),
        ((2,), 20, [38208, 37473, 35821, 34681]),
        ((2,), 0, [33478, 28116, 25374, 24030]),
        ((), 0, [21806, 20840, 20519, 20386]),
    ]:
        assert check_group(cs, m) == expected


if __name__ == "__main__":
    final()
    if len(sys.argv) > 1:
        replay(Path(sys.argv[1]))
