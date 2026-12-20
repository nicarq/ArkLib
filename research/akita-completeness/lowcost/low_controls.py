import itertools
from collections import Counter
from fractions import Fraction as F
from math import ceil, comb, factorial

from binary_low import loss, opposite, packed_rank
from low_charge import (
    BANDS,
    COLUMNS,
    FAMILIES,
    GAMMA,
    LEVELS,
    OLD,
    PPB,
    QUADRATIC,
    SCALE,
    WIDTH,
    B,
    G,
    compare,
    coverage,
    positive_hull,
    rate,
    wall,
)
from singlelow import T, ceiling, code, collision, digit, radical, slots
from tailsingle import (
    JUMP,
    N,
    absolute,
    cost,
    denom,
    error,
    evaluate,
    numerator,
    poly,
    reference,
)


def recurrence():
    for n in (2, 4, 8, 16):
        counts = [[0] * (n + 1) for _ in range(n + 1)]
        for x in range(1 << n):
            j = x.bit_count()
            order = 0
            while True:
                counts[order][j] += 1
                if order == n or x.bit_count() % 2:
                    break
                quotient = 0
                while x:
                    a = x.bit_length() - 2
                    assert a >= 0
                    quotient ^= 1 << a
                    x ^= 3 << a
                order += 1
                x = quotient
        assert all(tuple(counts[r]) == code(n, r) for r in range(n + 1))
    assert all(sum(code(128, r)) == 2 ** (128 - r) for r in range(129))
    print("binary weight recurrence, tested dimensions, full counts", 2, 4, 8, 16, 128)


def pack_transpose(x):
    ys = []
    for a in range(16):
        ys.extend([x >> a & 1, x >> (a + 64) & 1])
        ys.extend(
            ((x >> (a + 16 * j)) ^ (x >> (a + 128 - 16 * j))) & 1 for j in range(1, 4)
        )
    return sum(v << r for r, v in enumerate(ys))


def rank(rows):
    data = [x for x in rows if x]
    n = 0
    while data:
        pivot = max(data)
        data = [min(x, x ^ pivot) for x in data if x != pivot]
        n += 1
    return n


def packing():
    m = (1 << 128) - 1
    v = 1
    for nu in range(128):
        rows = [pack_transpose((v << i & m) ^ (v >> (128 - i))) for i in range(128)]
        assert rank(rows) == packed_rank(128 - nu)
        v ^= v << 1
    for a in range(128):
        cols = Counter(
            pack_transpose((1 << ((i + a) % 128)) ^ (1 << ((i + a + 64) % 128)))
            for i in range(128)
        )
        assert cols[0] == 32
        del cols[0]
        assert Counter(cols.values()) == {2: 16, 4: 16}
        assert rank(cols) == 32
    assert opposite() < F(16, 10**10)
    print("binary packing dimensions and opposite shifts", 128, 128)


def positions():
    low = [set() for _ in range(1024)]
    t1 = [set() for _ in range(1024)]
    for i in range(256):
        for k in range(16):
            low[(48 * i + k) % 1024].add(i)
    for r in range(109):
        for k in range(128):
            z = 15808 + 128 * r + k
            if z < 29696:
                t1[z % 1024].add(r)
    early = [set() for _ in range(256)]
    late = [set() for _ in range(109)]
    for i in range(1024):
        for k in range(11):
            r, j = divmod(16768 + 11 * i + k, 256)
            early[j].add(i)
            if r < 109:
                late[r].add(i)
    sizes = []
    examples = (11, 58, 104, 151)
    for p in range(1024):
        assert low[p] == set(slots(p))
        candidates = set.union(*(early[j] for j in low[p]))
        late_rows = set.union(*(late[r] for r in t1[p]))
        assert len(candidates) == 176
        assert late_rows.intersection(examples)
        assert len(t1[p]) >= 13 and all(r % 8 == next(iter(t1[p])) % 8 for r in t1[p])
        assert len(set(range(65, 73)).intersection(t1[p])) == 1
        sizes.append(len(candidates | late_rows))
    assert min(sizes) == 273
    for missing in examples:
        other = set(examples) - {missing}
        assert any(not any(late[r] & other for r in t1[p]) for p in range(1024))
    pairs = [(171 * j % 512, 171 * j % 512 + 512) for j in range(512)]
    assert sorted(x for pair in pairs for x in pair) == list(range(1024))
    assert all(3 * x % 512 == j for j, pair in enumerate(pairs) for x in pair)
    print(
        "actual low, T1 and joint tests",
        len(set(map(tuple, low))),
        min(sizes),
        examples,
    )


def moments():
    for v in range(4):
        table = [[F(1)] + [F()] * N]
        for n in range(1, N + 1):
            row = [F()] * (N + 1)
            for r in range(1, n + 1):
                size = comb(n - 1, r - 1) * sum(
                    (2 - int(i % 4 == 0)) ** r for i in range(128)
                )
                p = digit(r)
                a = sum(x for j, x in enumerate(p) if j % (2 << v) == 0)
                b = sum(x for j, x in enumerate(p) if j % (2 << v) == 1 << v)
                for k in range(n - r + 1):
                    y = size * table[n - r][k]
                    row[k] += a * y
                    row[k + 1] += b * y
            table.append(row)
            assert [ceil(x) for x in row[1 : n + 1]] == list(absolute(n)[v][1:])
    for v in (2, 3):
        for k in range(1, 17):
            from binary_low import binary_mass

            F()
            rates = []
            for nu in range(128):
                count = code(128, nu)[k] - code(128, nu + 1)[k]
                if not count:
                    continue
                p = (
                    collision(128 - nu)
                    if v == 2
                    else binary_mass(packed_rank(128 - nu))
                )
                if (v, k, nu) == (3, 2, 64):
                    p = min(p, opposite())
                rates.append((radical(p), F(count * factorial(k), 96**k)))
            dual = min(
                t + sum(max(F(), v0 - t) * c for v0, c in rates)
                for t, _ in rates + [(F(), F())]
            )
            assert loss(v, k) == ceiling(dual)
    ref = reference()
    assert ref[0] == 1 and ref[1] == 0 and ref[2] == 157352
    print("four label classes, reference and loss checks through degree", N)


def test_hull(p):
    y = [0] + [evaluate(p, i) ** 2 for i in range(1, 9521)]
    slopes = []
    for i in range(1, len(y)):
        u, n = y[i] - y[i - 1], 1
        while slopes and slopes[-1][0] * n > u * slopes[-1][1]:
            w, k = slopes.pop()
            u += w
            n += k
        slopes.append((u, n))
    assert min(u for u, n in slopes) >= 0
    answer = [0]
    for u, n in slopes:
        start = answer[-1]
        answer.extend(start + u * k // (2 * n) for k in range(1, 2 * n + 1))
    assert answer == positive_hull(p)
    return answer


def wall_test(i):
    actual = wall(i)
    prices = OLD[i]
    m, u = WIDTH[i], BANDS[i]
    assert all(x <= y for x, y in itertools.pairwise(prices))
    assert all(x <= y for x, y in itertools.pairwise(LEVELS))
    assert LEVELS[-1] == SCALE and LEVELS[0] == 0
    for k, y in enumerate(LEVELS[1:], start=1):
        first = 50 * k - 49 - u
        for x in range(max(0, (first - 21040) // m), min(14336, first // m) + 1):
            gap = max(0, first - m * x - (m - 1))
            value = m * (prices[x] - 1)
            a, b = actual[gap]
            assert 5 * b * y <= (3 * b + 5 * a) * value
    assert actual[0][0] == 0
    for k, (a, b) in enumerate(actual[1:], start=1):
        u, v = actual[k - 1]
        assert a * v >= u * b
    print("direct upward step checks", i, flush=True)


def rates_test(shift, h, beta, quadratic):
    errors = []
    for i in range(4):
        d, t = (2, QUADRATIC[shift][i]) if quadratic else FAMILIES[shift][i]
        p, scale, _mu, sq, marker = coverage(i, shift, d, t)
        hull = test_hull(p)
        assert all(
            5 * scale * y * b >= 5 * a for y, (a, b) in zip(hull, wall(i)[shift:])
        )
        a, b = wall(i)[shift + marker]
        assert 999 * scale * hull[marker] * b < 1000 * a
        n, e = rate(i, shift, h, quadratic)
        assert n == sum(F(x) * scale * reference()[k] for k, x in enumerate(sq))
        for profile in (h, -1):
            z = sum(abs(q) * error(k, profile) for k, q in enumerate(sq))
            assert e**2 >= T * scale**2 * z**2
        assert n < beta * B
        errors.append(WIDTH[i] * OLD[i][-1] * e**2 / (4 * (beta * B - n)))
    total = sum(errors[i] for i in COLUMNS)
    result = ceil((total + T * SCALE * F(218, 2**289)) * 5 * GAMMA * PPB / G)
    assert result == compare(shift, h, beta, quadratic)[0]
    print(
        "guard shift, h, beta fraction, quadratic, fee ppb",
        shift,
        h,
        beta,
        quadratic,
        result,
        flush=True,
    )


def clip():
    assert JUMP == max(b - a for a, b in itertools.pairwise(LEVELS))
    for h in (-1, 5, 7, 8, 11):
        for t in (4400, 5000, 5500, 6000, 7000):
            d = min(range(3, 9), key=lambda d: cost(d, t, h))
            p, _sq = poly(d)
            c = denom(d, t)
            assert all(
                50 * c * evaluate(p, x) ** 2 >= 2 * x - t + 49
                for x in range((t - 49) // 2, 9521)
            )
            assert all(error(r, h) >= error(r, -1) for r in range(2 * d + 1))
            charge = JUMP * c * numerator(d, h)
            assert ceil(charge + F(218 * PPB, 2**289)) == cost(d, t, h)
            print("clip h shift degree and raw fee ppb", h, t, d, cost(d, t, h))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    recurrence()
    packing()
    positions()
    moments()
    clip()
    for i in range(4):
        wall_test(i)
    for shift, h, a, q in [
        (0, 8, 5, False),
        (600, 8, 20, False),
        (600, -1, 20, False),
        (800, 7, 40, False),
        (800, 6, 40, False),
        (1000, 7, 60, False),
        (600, 5, 40, True),
        (0, 4, 40, True),
    ]:
        rates_test(shift, h, F(a, 100), q)
