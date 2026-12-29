from fractions import Fraction as F
from functools import cache
from math import ceil, comb, gcd, isqrt

from wholelow import cap, upper

assert __debug__

q = 2**32 - 99
Q = q**4
scale = 1 << 120
unit = 1 << 13


def check_words():
    m = 1 << 20
    for x in range(m):
        lo, hi = x, x + 1
        a = b = 1
        for j in range(6):
            if j < 3:
                a *= hi
            else:
                b *= m - lo if j == 3 else hi
            u, v = 2 * lo - m, 2 * hi - m
            lo = 0 if u <= 0 <= v else min(u * u, v * v) // m
            hi = -(-max(u * u, v * v) // m)
        assert a**4 * b * 100**10 <= m**15 * 73**10
    for i in range(10000):
        u, v = F(i, 10000), F(i + 1, 10000)
        assert (1 - u * u) * max(abs(1 - 2 * u * u), abs(1 - 2 * v * v)) ** 2 * (
            1 + F(3, 2) * v
        ) ** 2 <= F(6, 5) ** 2
    assert F(7, 16) + F(3, 4 * 8) <= F(73, 100) * F(3, 4)
    for n in range(1, 10):
        assert ((F(6, 5) * F(73, 100) ** n * 2**32 + 99) / q) ** 2 <= F(4, 5) ** n


def slopes():
    k = [
        sum((-1) ** i * comb(h, i) * comb(128 - h, 31 - i) for i in range(32))
        for h in range(129)
    ]
    a = [max([0] + k[i:65]) + max([0] + [-z for z in k[i:65]]) for i in range(129)]
    for n in range(129):
        prob = min(F(1), F(sum(comb(n, i) * a[i] for i in range(n + 1)), 1 << (98 + n)))
        for r, s in [(76, 61), (74, 80), (70, 222), (66, 520)]:
            assert (
                min(
                    prob**100, F(sum(comb(128 - n, i) for i in range(32)), 2**98) ** 100
                )
                <= F(r, 100) ** (100 * n) * 2**s
            )
    assert 128**640 < 2**512 * (31**31 * 97**97) ** 5


def geometry():
    for r in set(range(12)) - {6}:
        sizes = []
        for e in range(4):
            m = 64 * r + 16 * e
            cols = [(m + l) // 3 for l in range(14) if (m + l) % 3 == 0]
            sizes.append(len(cols))
            assert len(cols) in (4, 5)
            assert all(c not in range(129, 141) for c in cols)
            n = len(cols) * 8
            for c in range(len(cols)):
                masks = []
                for b in range(65, 110):
                    start = 256 * b + cols[0] - 16768
                    if not 0 <= start < 11264:
                        continue
                    assert start + len(cols) <= 11264
                    offset = 8 * start % 11
                    masks.append(offset)
                assert sorted(masks) == sorted(list(range(11)) * 4)
                total = 0
                for i in masks:
                    for j in range(c * 8, c * 8 + 8):
                        digit = (i + j) % 11
                        total += int(1 <= digit <= 9 and 0 <= j - digit <= n - 11)
                assert total * 16 >= (1792 if c in [0, len(cols) - 1] else 4544)
        for e in range(4):
            for flip in (1, 2):
                assert max(sizes[e], sizes[e ^ flip]) == 5
    for start in (0, 1):
        starts = [start + 3 * i for i in range(5)]
        cases = set()
        for m in range(1, 16):
            axis = m & -m
            for pat in range(16):
                if pat & ~m:
                    continue
                if sum(bool((l ^ pat) & axis) for l in starts[:4]) < 2:
                    if m == 12:
                        cases.add((axis, "double", pat))
                        assert sum(bool((l ^ pat) & m) for l in starts[:4]) >= 2
                        continue
                    assert m == axis and axis >= 4 and not pat
                    for last in [0, axis]:
                        cases.add((axis, "back", last))
                        assert sum(bool((l ^ last) & axis) for l in starts[1:]) >= 2
                else:
                    cases.add((axis, "forward", pat & axis))
        assert len(cases) <= 12
    assert 210**4 < q


def lower_log(x):
    k = x.numerator.bit_length() - x.denominator.bit_length()
    if x < F(2) ** k:
        k -= 1
    z = int(scale * x / F(2) ** k)
    assert scale <= z < 2 * scale
    result = k
    for _ in range(unit.bit_length() - 1):
        z = z * z // scale
        result *= 2
        if z >= 2 * scale:
            result += 1
            z //= 2
    return result


def roots():
    weights = []
    z = scale // 2
    for _ in range(unit.bit_length() - 1):
        z = isqrt(z * scale) + 1
        weights.append(z)
    row = [scale]
    for z in reversed(weights):
        row += [-(-r * z // scale) for r in row]
    return row


table = roots()


def bound(d, p):
    h = upper(F(4, 5) ** (128 * p), d)
    for a, b in [
        (76, F(61, 100)),
        (74, F(4, 5)),
        (70, F(222, 100)),
        (66, F(520, 100)),
        (50, F(-lower_log(1 / (cap(d) * 2**d)), unit)),
    ]:
        yield lower_log(1 / (F(a, 100) + F(100 - a, 100) * h)), ceil(b * unit)


@cache
def costs(p, m, total):
    lines = [(d, list(bound(d, p))) for d in range(4, 129, 4)]
    values = []
    for missing in range(total + 1):
        amount = scale
        for d, terms in lines:
            gain = (
                max(0, max(s * (total - missing) * d // 128 - m * t for s, t in terms))
                // p
            )
            k, j = divmod(gain, unit)
            amount += -(-(table[j] << (d // 4 - 1)) // (1 << k))
        values.append(-lower_log(F(scale, amount)))
    assert values == sorted(values)
    return values


def clipped():
    rates = costs(8, 24, 1728)
    row = [rates[sum(7 - j // 64 for j in range(min(i, 384)))] for i in range(512)]
    t = row
    for _ in range(7):
        t = [max(t[i - j] + row[j] for j in range(i + 1)) for i in range(512)]
    print("ordered", t[-1] / unit)
    assert t[-1] <= F(130, 3) * unit


def slope(v):
    return max(F(t - v[0], i) for i, t in enumerate(v) if i)


def full(p, r, target):
    assert F(8, p) + F(12, r) <= 1
    e = costs(p, 28, 1792)
    c = costs(r, 44, 4544)
    v = [e[sum(7 - j // 64 for j in range(min(i, 448)))] for i in range(512)]
    a, b = slope(e), slope(v) * 511
    s = F(0)
    u = F(0)
    for j in range(4600):
        if j:
            s = max(s, F(c[min(j, 4544)] - c[0], j))
        u = max(u, min(a * (4599 - j), b) + j * s)
    price = 8 * e[0] + 12 * c[0] + u
    print(p, r, float(price / unit))
    assert price <= target * unit


def budget():
    rare = 1 + len(
        {(a // gcd(a, b), b // gcd(a, b)) for a in range(-60, 61) for b in range(1, 61)}
    )
    assert rare == 4408 and F(63, 100) ** 3 >= F(1, 4)
    z = F(2) ** (55 - 256)
    low = F(2) ** (55 - 160)
    hot = F(63, 100) * F(2) ** (44 - 128)
    cold = F(63, 100) * F(2) ** (44 - 256)
    j = F(1024, Q**2) + F(8, Q) * (2 * z + 4 * low + 12 * cold) + F(2) ** (316 - 576)
    mass = F(101, 100) * (
        11 * 64 * 4 * 2**12 * ((q * q - 1) * j + rare * (q - 1) * 12 * hot * F(8, Q))
        + F(4, Q**2)
    )
    print("paired", float(mass * 2**136))
    assert mass < F(221, 1000) * F(2) ** -136
    total = F(754, 1000) + mass * 2**136 + F(2) ** (136 - 1290) + F(105, 100) / 1024
    assert total < F(999, 1000)


if __name__ == "__main__":
    slopes()
    geometry()
    clipped()
    full(14, 28, 55)
    full(40, 40, 158)
    budget()
    check_words()
