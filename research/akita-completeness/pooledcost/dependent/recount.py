from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb

TARGETS = [6, 13, 20, 26, 31, 36, 41, 46, 51, 55, 59, 61]
MESH = 1 << 80


def envelope():
    needed = 1 << 98
    blocks = {}
    last = 31
    for a in range(127, -1, -1):
        if a >= last and comb(a, last) <= needed:
            blocks[a] = last
            needed -= comb(a, last)
            last -= 1
        if not needed:
            break
    assert len(blocks) == 30 and needed == 0

    @cache
    def term(i, n):
        if i not in blocks:
            return 0
        row = [1] + [0] * blocks[i]
        for j in range(i):
            for k in range(len(row) - 1, 0, -1):
                row[k] += row[k - 1] * (-1 if j < n else 1)
        return row[-1]

    def step(i, n, total, z):
        if i not in blocks:
            return total
        return term(i, n) + (1 - 2 * z) * total

    vals = [(0, 0)]
    for i in range(121):
        nxt = [[] for _ in range(i + 2)]
        for n, row in enumerate(vals):
            for z, total in product((0, 1), row):
                nxt[n + z].append(step(i, n, total, z))
        vals = [(min(a), max(a)) for a in nxt]
    num = 0
    for n, pair in enumerate(vals[:61]):
        for suffix in product((0, 1), repeat=6):
            rate = Q(259, 500) ** n
            for ratio, z in zip((56, 64, 68, 68, 68, 82), suffix, strict=True):
                if z:
                    rate *= Q(ratio, 100)
            rate += Q(19, 10000) * Q(77, 100) ** n
            for total in pair:
                m = n
                for i, z in enumerate(suffix, 121):
                    total = step(i, m, total, z)
                    m += z
                assert abs(total) <= (1 << 98) * rate
                num += 1
    print("position recursion, endpoint and suffix checks", num)


@cache
def return_probability(k, h, a):
    row = [1] + [0] * (k - 1)
    for _ in range(h):
        row = [
            (2000 + 2 * a) * n + (1000 - a) * (row[i - 1] + row[(i + 1) % k])
            for i, n in enumerate(row)
        ]
    assert sum(row) == 4000**h
    return Q(row[0], 4000**h)


def upper(x, h):
    lo, hi = 0, MESH
    y = x * MESH**h
    while hi**h < y:
        hi *= 2
    while lo + 1 < hi:
        r = (lo + hi) // 2
        if r**h < y:
            lo = r
        else:
            hi = r
    return Q(hi, MESH)


def uniform(k, h):
    a = 2 * return_probability(k, h, 518) ** 121
    for x in [560, 640, 680, 680, 680, 820]:
        a *= return_probability(k, h, x)
    b = 2 * return_probability(k, h, 770) ** 121
    x = upper(a, h) + Q(759, 1000) ** 121
    y = upper(b, h) + Q(885, 1000) ** 121
    return upper(x + Q(19, 10000) * y, 1) ** (2 * h)


@cache
def moment(k, t):
    if t % 2:
        return upper(moment(k, t + 1) * moment(k, t - 1), 2)
    n = 0
    for i in range(t * (k - 1) + 1):
        if (i - t // 2 * (k - 1)) % 16:
            continue
        n += sum(
            (-1) ** j * comb(t, j) * comb(i - j * k + t - 1, t - 1)
            for j in range(i // k + 1)
        )
    return Q(16 * n, k**t)


@cache
def density(k, t):
    masks = [((v & -v).bit_length() - 1) for v in range(1, 256)]
    d = sum(upper(Q(4 ** max(0, j - 1)), t) for j in masks) / 255
    if k == 16:
        rate = 2**144 if t == 1 else moment(8, t) ** 112 * moment(4, t) ** 16
    else:
        rate = 2**16 if k == 8 else 1
    return upper(d**t * rate**2, 1)


def lists(remaining, order):
    if order == 1:
        yield (), 1
        return
    for total in range(remaining + 1):
        factor = comb(remaining, total) * (order**8 - (order // 2) ** 8) ** total
        for seq, mass in lists(remaining - total, order // 2):
            yield (((order, total),) + seq if total else seq), factor * mass


def confirm():
    entries = [(s, n) for s, n in lists(16, 16) if s]
    assert sum(n for s, n in entries) == 2**512 - 1 and len(entries) == comb(20, 4) - 1
    for h, b in enumerate(TARGETS, 14):
        rates = {
            (k, t): uniform_cost * density(k, t)
            for k in (16, 8, 4, 2)
            for uniform_cost in [uniform(k, h)]
            for t in range(1, 17)
        }
        score = sum(n * min(rates[p] for p in s) for s, n in entries)
        assert (Q(2**32, 4294967197) ** 1024) * score * 4**b < 1
    print(
        "orders by occupied lanes, slot counts, exponents",
        len(entries),
        len(TARGETS),
        TARGETS,
    )


if __name__ == "__main__":
    envelope()
    confirm()
