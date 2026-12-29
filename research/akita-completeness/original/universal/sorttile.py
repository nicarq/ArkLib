import sys
from collections import Counter
from functools import cache
from itertools import accumulate, pairwise
from pathlib import Path

from outputtest import table, unconditional
from rawface import CAPS, ROWS, eta
from rawface import MAX_PLANE as M
from replayspectral import run
from spectralbill import UNIT, Q, fixed_tests, scale, up

assert __debug__

HALF = [13196, 22102, 29832, 37038, 43930, 50604, 57120, 63510]
LATE = {(30 + i) % 64: i for i in range(230, 290) if i % 10 < 4}


def delta(c):
    d = [v - u for v, u in zip(c, [0] + c[:-1], strict=True)]
    assert d == sorted(d, reverse=True)
    return d


@cache
def convex(price, k, m):
    vals = [price(k, i) for i in range(m + 1)]
    chain = []
    for j, v in enumerate(vals):
        while len(chain) > 1:
            a, b = chain[-2:]
            if (vals[b] - vals[a]) * (j - b) < (v - vals[b]) * (b - a):
                break
            chain.pop()
        chain.append(j)
    hull = [vals[0]]
    for i, j in pairwise(chain):
        hull.extend(
            vals[i] + (vals[j] - vals[i]) * (x - i) // (j - i)
            for x in range(i + 1, j + 1)
        )
    gaps = list(accumulate((v - z for v, z in zip(vals, hull, strict=True)), max))
    assert all(v >= z for v, z in zip(vals, hull, strict=True))
    return hull, gaps


def tile(price, k, base, caps):
    if not caps:
        return sum(price(k, up(v, 50)) for v in base)
    w = sorted(base, reverse=True)
    for c in caps:
        w = [u + v for u, v in zip(w, delta(c), strict=True)]
    u = [v + 49 for v in w]
    h, gap = convex(price, k, 100 * up(u[0] + 50, 5000))
    return sum(
        h[v // 50]
        + up((h[v // 50 + 1] - h[v // 50]) * (v % 50), 50)
        + 1
        + gap[s // (50 * i)]
        for i, (v, s) in enumerate(zip(u, accumulate(u), strict=True), 1)
    )


def tests(e, test, improve, overrides=None):
    openings = {r: CAPS for r in ROWS} if improve else {}
    if overrides:
        openings.update(overrides)
    assert set(openings) <= set(range(30))
    if test:
        t, *_, g, n, b = test
        h, price = table(test)
        fee = Q(g * b * scale + 8 * n * h, t * scale)
        primary = {
            j
            for j in range(300)
            if j // 10 in {12, 13, *range(16, 23)}
            or n >= 126
            and 23 <= j // 10 <= 28
            and j % 10 >= 4
        }
        assert len(primary) == n
    else:
        price = unconditional
        fee = 0
        primary = set()
    old = new = 0
    changes = {s: [] for s in range(24, 29)}
    for z in range(64):
        opening = z in openings
        caps = [openings[z]] if opening else []
        group = set(range((z - 30) % 64, 300, 64))
        n = len(group & primary)
        v = [
            sum(e[j:3072:512])
            + 224 * (80 <= j < 272)
            + (M if j < 240 and not opening else 0)
            + sum(e[3312 + 8 * i + j % 8] for i in group - primary)
            for j in range(z * 8, z * 8 + 8)
        ]
        raw = tile(price, n, v, caps)
        old += raw
        if z not in LATE:
            new += raw
            continue
        t = LATE[z]
        assert t in group - primary
        w = [a - e[3312 + 8 * t + j] for j, a in enumerate(v)]
        bound = tile(price, n, w, [*caps, HALF])
        new += bound
        if t // 10 != 23:
            changes[t // 10].append(raw - bound)
    assert all(len(c) == 4 for c in changes.values())
    return tuple(
        (fee + Q(v, UNIT)) / 512
        for v in (old, new + sum(max(c) for c in changes.values()))
    )


def replay(dirs):
    rows = [
        (s.name, run(s))
        for path in dirs
        for s in path.iterdir()
        if (s / "L3_n0_input.i8").exists()
    ]
    if not rows:
        return
    for f in (None, *fixed_tests):
        for improve in (True, False):
            values = [(tests(e, f, improve), s) for s, e in rows]
            print(0 if not f else f[7], improve, end=" ")
            for i in (0, 1):
                v, s = max((v[i], s) for v, s in values)
                print(float(v), s, sum(x[i] <= Q(39, 40) for x, _ in values), end=" ")
            print()


@cache
def law(n):
    a = Counter()
    b = Counter()
    for x in range(-8, 8):
        for y in range(-8, 8):
            k = x * x + 2 * y * y
            a[k] += 1
            b[k] += 16 * n * (x * x + 6 * y * y)
    values = [1]
    terms = [(k, c, b[k] + k * c) for k, c in a.items() if k]
    for j in range(1, 7168 * n + 1):
        u, r = divmod(
            sum((w - j * c) * values[j - k] for k, c, w in terms if k <= j), j
        )
        assert u >= 0 and r == 0
        values.append(u)
    total = 1 << (256 * n)
    assert sum(values) == total
    assert sum(i * w for i, w in enumerate(values)) == 2408 * n * total
    return list(accumulate(values))


def cap(n, bits):
    a = law(n)
    return 2 * next(i for i, c in enumerate(a) if (a[-1] - c) << bits <= a[-1])


def verify_charge():
    old = Q(1, 2**152)
    other_half = Q(48, 2**168)
    previous = Q(1, 2**165) + Q(1, 2**163) + Q(24, 2**335)
    scans = Q(2 * 2**26, 2**187)
    assert old + other_half + previous + scans + Q(256, 2**2000) < Q(1, 2**151)
    q = 2**32 - 99
    for h in range(1, 17):
        assert 2 ** (8192 * (4 * h - 1) + 2000) * q**64 < q ** (1024 * h)
    extra = Q(1, 2**151) + 48 * 255 * eta**64 * Q(1, 2**166)
    assert extra < Q(1, 2**150)
    assert Q(84, 100 * 2**136) + extra < Q(85, 100 * 2**136)
    assert Q(1, 2**24) + extra < Q(1, 2**23)
    assert len(LATE) == 24
    assert [cap(i, 166) for i in range(1, 9)] == HALF
    print("subset bounds", HALF)


def verify_tile():
    from itertools import product

    vals = [0, 1, 3, 9, 10, 15, 22, 25, 41]

    def cost(_, i):
        return vals[min(i, 8)]

    for c in ([], [[60, 110, 150]], [[110, 195, 225], [70, 120, 155]]):
        base = [50, 51, 63]
        bound = tile(cost, 0, base, c)
        for x in product(range(0, 201, 10), repeat=3):
            u = sorted(x, reverse=True)
            if any(a > sum(l[i] for l in c) for i, a in enumerate(accumulate(u))):
                continue
            assert (
                sum(cost(0, up(v + w, 50)) for v, w in zip(base, x, strict=True))
                <= bound
            )

    zero = [0] * 5904
    for f in (None, *fixed_tests):
        values = [tests(zero, f, a) for a in (False, True)]
        print("zero", [[float(x) for x in ys] for ys in values])
        assert max(max(xs) for xs in values) <= Q(39, 40)
    e = [(i * 7919) % 8000 for i in range(5712)] + [0] * 192
    c = tests(e, None, False)
    assert c[0] == Q(
        sum(
            unconditional(
                0,
                up(
                    sum(e[j:3072:512])
                    + 224 * (80 <= j < 272)
                    + M * (j < 240)
                    + sum(e[3312 + (j - 240) % 512 : 5712 : 512]),
                    50,
                ),
            )
            for j in range(512)
        ),
        512 * UNIT,
    )
    for t in [230, 231, 232, 233]:
        for j in range(8):
            e[3312 + t * 8 + j] = M
    assert tests(e, None, False)[1] == c[1]


if __name__ == "__main__":
    verify_charge()
    verify_tile()
    replay(map(Path, sys.argv[1:]))
