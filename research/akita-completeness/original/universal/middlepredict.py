import sys
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))

from certificate import P, cos_range, power_up, up
from earlier import G, abs_hat

assert __debug__


def convolution(a, b):
    v = Counter()
    for x, m in a.items():
        for y, n in b.items():
            v[x + y] += m * n
    return v


@cache
def piece(d, a, b):
    z = Counter()
    for j in range(max(0, a + b - d), min(a, b) + 1):
        fixed = comb(d, a) * comb(a, j) * comb(d - a, b - j) * (1 << (a + b - j))
        for l in range(j + 1):
            z[a + b - 2 * j + 4 * l] += fixed * comb(j, l)
    return z


@cache
def exact():
    z = Counter()
    for a in range(32):
        for b in range(32):
            w = {2 * i: x for i, x in piece(96, 31 - a, 31 - b).items()}
            z.update(convolution(piece(32, a, b), w))
    assert sum(z.values()) == (comb(128, 31) << 31) ** 2
    assert z[0] == comb(128, 31) << 31
    z = convolution(z, z)
    assert sum(z.values()) == (comb(128, 31) << 31) ** 4
    return z


@cache
def gamma(x):
    return power_up(int(G * P), x)


def lemma():
    assert G * P == int(G * P)
    for i in range(217):
        assert abs_hat([1] * 16, i) <= G ** min(192, i * i)


@cache
def costs(a):
    assert 0 < a <= 24
    c = cos_range(15)[0]
    assert 0 < c < P
    b = [comb(2 * a, a + i) * (1 if i == 0 else 2) for i in range(a + 1)]
    r = Counter()
    for i in range(a + 1):
        for j in range(i + 1):
            d = i * i + j * j
            factor = min(d, Q(12 * d, (i + j) ** 2)) if d else 0
            r[factor] += b[i] * b[j] * (1 if i == j else 2)
    return {
        x: up(
            sum(k * gamma(int(x * f)) for f, k in r.items()) * P ** (4 * a),
            (2 * c) ** (4 * a),
        )
        for x in exact()
    }


@cache
def price(m, a):
    z = sum(w * costs(a)[x] ** m for x, w in exact().items())
    return Q(1001 * z, 1000 * P**m * 2**516)


def mismatches(n, e, m, a):
    return price(m, a) * comb(n, m) / comb(n - e, m)


@cache
def relaxed(k, cap):
    assert k in (4, 6) and cap in (1, 2)
    terms = [
        (
            i,
            min(cap, (i - 2 * j) ** 2),
            comb(k, i) * comb(i, j) * (2 if j + j < i else 1),
        )
        for i in range(k + 1)
        for j in range(i // 2 + 1)
    ]
    target = 31 * k
    bits = 136 * k
    expected = comb(128 * k, target) << target
    assert expected < (1 << bits)
    mask = (1 << bits) - 1
    coeff = [1] + [0] * target
    for index in range(128):
        w = 1 if index % 4 == 0 else 2
        shifts = [(i, l * bits * w, b) for i, l, b in terms]
        lo = max(0, target - (127 - index) * k)
        for n in range(min(target, (index + 1) * k), lo - 1, -1):
            coeff[n] = sum(
                (coeff[n - i] * b) << shift for i, shift, b in shifts if i <= n
            )
    v = coeff[target]
    dist = {}
    for i in range(224 * cap + 1):
        if v & mask:
            dist[i] = v & mask
        v >>= bits
    assert not v and sum(dist.values()) == expected
    return dist


@cache
def clipped(n, a, k, cap):
    assert 4 * k * a <= 216
    c = cos_range(15)[0]
    b = [comb(2 * a, a + i) * (1 if i == 0 else 2) for i in range(a + 1)]
    r = Counter()
    for i, x in enumerate(b):
        for j, y in enumerate(b):
            r[min(i * i + j * j, 24 // cap)] += x * y
    total = 0
    for x, w in relaxed(k, cap).items():
        num = sum(y * gamma(x * i) for i, y in r.items())
        total += w * up(num * P ** (4 * a), (2 * c) ** (4 * a)) ** n
    return Q(1001 * total, 1000 * P**n * 2 ** (129 * k))


def blocks():
    need = []
    for a in range(8):
        group = []
        for t in range(65, 109):
            if t % 8 != a:
                continue
            group.append(
                sum(
                    (16768 + 11 * i) // 256 == t == (16778 + 11 * i) // 256
                    for i in range(1024)
                )
            )
        need.append([sum(sorted(group)[: len(group) - k + 1]) for k in (4, 5, 6)])
    assert min(v[0] for v in need) == 44
    assert min(v[1] for v in need) == 22
    assert need[4] == [66, 44, 22]


def verify():
    lemma()
    blocks()
    for n, e, m, a, b in (
        (64, 0, 64, 13, 225),
        (64, 8, 52, 21, 190),
        (64, 12, 50, 23, 175),
        (128, 0, 128, 4, 239),
        (128, 16, 71, 10, 208),
        (128, 32, 59, 15, 186),
        (128, 48, 53, 20, 164),
    ):
        assert 0 < m <= n - e and 8 * a <= 192
        assert mismatches(n, e, m, a) * 2**b < 1
        print("2+2", n, e, m, a, b)
    for n, a, cap, four, five, six in (
        (64, 9, 1, 148, 160, 171),
        (128, 4, 2, 151, 163, 175),
    ):
        x = clipped(n, a, 4, cap)
        y = clipped(n, a, 6, 2)
        assert x * 2**four < 1 and x * y * 2 ** (2 * five) < 1 and y * 2**six < 1
        print("separate", n, four, five, six)
    missing = Q(1, 2**320)
    assert missing + Q(7, 2**151) + Q(2, 2**160) < Q(1, 2**148)
    assert missing + 256 * (Q(7, 2**163) + Q(2, 2**171)) < Q(1, 2**152)
    coarse = 7 * clipped(128, 4, 4, 2) + 2 * clipped(64, 9, 4, 1)
    repeated = Q(7, 2 ** (186 - 24)) + Q(2, 2 ** (175 - 16))
    assert (coarse + repeated + missing + Q(1, 2**40000)) * 2**136 < Q(4, 10000)
    assert 99155 + 40 < 99200
    assert Q(755 + 7500, 100000) + Q(1, 1024) < Q(85, 1000)
    assert Q(2**32, 2**32 - 99) ** 4096 < Q(1001, 1000)


if __name__ == "__main__":
    verify()
