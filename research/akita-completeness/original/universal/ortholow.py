from decimal import Decimal, localcontext
from fractions import Fraction as Q
from functools import cache
from math import ceil, comb, factorial, isqrt

from blocklow import CUTS, cost, lazy, rho, subgroup
from dyadic import cell, mul
from valuation import table

assert __debug__

K = 24
MEAN = 629408
B = 1 << 256


@cache
def squares(h, l, copies):
    assert copies in (1, 2)
    return sequence_power(cell(h, l), copies)[::2][: 2 * K + 1]


def precision(copies):
    return 1 << (1280 if copies == 1 else 1400)


def ordinary_product(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return tuple(r)


def ordinary_power(a, n):
    if not n:
        return (1,)
    if n == 1:
        return tuple(a)
    z = ordinary_power(a, n // 2)
    z = ordinary_product(z, z)
    return ordinary_product(z, a) if n % 2 else z


def sequence_power(a, n):
    if not n:
        return (1,) + (0,) * (len(a) - 1)
    if n == 1:
        return a
    z = sequence_power(a, n // 2)
    z = mul(z, z)
    return mul(z, a) if n % 2 else z


@cache
def orthogonal(copies=1):
    base = squares(1, 1, copies)
    T = precision(copies)
    size_bits = 29 if copies == 1 else 31
    assert base[1] == copies * MEAN and (19040 * copies) ** 2 < 2**size_bits
    data = []
    p = [Q(1)]
    prev = []
    last = Q(1)
    for i in range(K + 1):

        def dot(k, p=p):
            return sum(x * base[j + k] for j, x in enumerate(p))

        assert all(dot(k) == 0 for k in range(i))
        h = dot(i)
        assert p[-1] == 1 and h > 0
        scaled = tuple((1 if x > 0 else -1) * isqrt((x * x * T**2) // h) for x in p)
        data.append((p, h, scaled))
        if i < K:
            a = dot(i + 1) / h + (p[-2] if i else 0)
            c = h / last
            prev, p = (
                p,
                [x - a * y - c * z for x, y, z in zip([0] + p, p + [0], prev + [0, 0])],
            )
            last = h
    assert (K + 1) * 2 ** (size_bits * K) * 2**570 < T
    return data


def scalar(label, w):
    y = tuple(w * (2 * (x - 8) ** 2 - 43) for x in range(16))
    signs = {0: (1,), 8: (1, -1), 4: (1, 0, -1, 0)}[label]
    sums = [
        sum(signs[i % len(signs)] * x**k for i, x in enumerate(y))
        for k in range(4 * K + 1)
    ]
    assert all(t % 16 == 0 for t in sums)
    return tuple(t // 16 for t in sums)


@cache
def parity_row(w, active, copies):
    n = copies * (32 if w == 1 else 96)
    return mul(
        sequence_power(scalar_cached(w, 8), active),
        sequence_power(scalar_cached(w, 0), n - active),
    )


@cache
def scalar_cached(w, label):
    return scalar(label, w)


def classes(n, l):
    return ordinary_power(
        tuple(comb(l, j) if j % 2 == 0 else 0 for j in range(l + 1)), n // l
    )


@cache
def diagonal(copies=1):
    single, double = 32 * copies, 96 * copies
    T = precision(copies)
    polys = [r[2] for r in orthogonal(copies)]
    prods = {
        (i, j): ordinary_product(polys[i], polys[j])
        for i in range(K + 1)
        for j in range(i + 1)
    }
    totals = [[[0] * (K + 1) for _ in range(K + 1)] for _ in range(4)]
    ns = [(classes(single, l), classes(double, l)) for l in (8, 16, 32)]
    ns.append(
        (
            [comb(single, j) for j in range(single + 1)],
            [comb(double, j) for j in range(double + 1)],
        )
    )
    assert mul(parity_row(1, 0, copies), parity_row(2, 0, copies))[::2] == squares(
        1, 1, copies
    )
    for a in range(min(single, 4 * K) + 1):
        for b in range(min(double, 4 * K - a) + 1):
            mult = [x[a] * y[b] for x, y in ns]
            v = mul(parity_row(1, a, copies), parity_row(2, b, copies))[::2]
            r = (a + b + 1) // 2
            assert not any(v[:r])
            for (i, j), p in prods.items():
                if r >= len(p):
                    continue
                z = abs(sum(x * y for x, y in zip(p[r:], v[r:])))
                for h, m in zip(totals, mult, strict=True):
                    h[i][j] += z * m
    bounds = []
    assert 2 ** (128 * copies) * 3 * 2**256 <= 2**570
    for idx, H in enumerate(totals):
        t = Q(3 if idx < 3 else 2, 5)
        d = []
        for i in range(K + 1):
            v = sum(
                (Q(H[max(i, j)][min(i, j)], T * T) + Q(1, B)) * t ** (j - i)
                for j in range(K + 1)
            )
            d.append(ceil(v * B))
            assert d[-1] >= B
        bounds.append(tuple(d))
    return tuple(bounds)


@cache
def local_grid(w, up, copies):
    mean = copies * MEAN
    moment = mul(squares(1, 1, copies), [(-mean) ** i for i in range(2 * K + 1)])
    ans = []
    for i, (p, h, _) in enumerate(orthogonal(copies)):
        q = [
            sum(x * comb(j, k) * mean ** (j - k) for j, x in enumerate(p) if j >= k)
            for k in range(i + 1)
        ]
        out = []
        for k in range(K + 1):
            v = sum(x * moment[j + k] for j, x in enumerate(q))
            assert v >= 0 and (k >= i or not v)
            if v == 0:
                out.append(0)
                continue
            v *= Q(B * w**k, (60 * mean) ** k * factorial(k))
            out.append(isqrt(v * v // h) + up)
        ans.append(out)
    return ans


@cache
def local_matrix(w, index, up, copies):
    D = diagonal(copies)[index]
    G = local_grid(w, up, copies)
    return tuple(
        tuple(
            (sum(d * g[i] * g[j] for d, g in zip(D, G)) + up * (B * B - 1)) // (B * B)
            for j in range(K + 1)
        )
        for i in range(K + 1)
    )


def multiply(U, V, up):
    A = [[0] * (K + 1) for _ in range(K + 1)]
    shift = up * (B - 1)
    for i in range(K + 1):
        for j in range(i + 1):
            x = sum(
                U[t][z] * V[i - t][j - z] for t in range(i + 1) for z in range(j + 1)
            )
            A[i][j] = A[j][i] = (x + shift) // B
    return tuple(map(tuple, A))


@cache
def repeat(n, w, index, up, copies=1):
    if not n:
        return tuple(
            tuple(B if i + j == 0 else 0 for j in range(K + 1)) for i in range(K + 1)
        )
    if n == 1:
        return local_matrix(w, index, up, copies)
    return multiply(
        repeat(n // 2, w, index, up, copies),
        repeat(n - n // 2, w, index, up, copies),
        up,
    )


@cache
def low(n, c, up):
    coeff = [0, 13, 21, 25]
    A = [multiply(repeat(n - c, 25, i, up), repeat(c, 60, i, up), up) for i in range(4)]
    return tuple(
        tuple(
            sum(M[i][j] << (25 - price) for M, price in zip(A, coeff))
            for j in range(K + 1)
        )
        for i in range(K + 1)
    )


@cache
def extra_cell(s, copies=1):
    assert s in (8, 16, 32)
    t = 128 // s
    v = scalar_cached(1, 4)
    x = tuple(a + b for a, b in zip(scalar_cached(1, 0), scalar_cached(1, 8)))
    a = tuple(
        i + j
        for i, j in zip(
            sequence_power(x, t), sequence_power(tuple(2 * z for z in v), t)
        )
    )
    y = sequence_power(a, 32 * copies // t)
    return mul(y, sequence_power(tuple(z << j for j, z in enumerate(y)), 3))[::2]


def verify_binary(s, bits):
    n = s - 32
    k = 32 // n
    v = [comb(k, j // 2) if j % 2 == 0 else 0 for j in range(2 * k + 1)]
    v[k] += 2**k
    z = ordinary_power(v, n)
    assert sum(z) == 2**s
    assert sum(x * table(128, 2 * i)[31] ** 2 for i, x in enumerate(z)) <= 1 << (
        2 * 98 + s - bits
    )


def spacings():
    for t in range(65, 109):
        assert any(
            (16768 + 11 * g) // 256 == (16778 + 11 * g) // 256 == t for g in range(1024)
        )
    for a in range(8):
        late = tuple(t for t in range(65, 109) if t % 8 == a)
        blocks = [(28 + 8 * a + z) % 64 for z in range(8)]
        parts = [blocks] if a != 4 else [blocks[:4], blocks[4:]]
        for part in parts:
            for r in range(3):
                ks = [k for k in part if k % 3 == r]
                assert ks == list(range(ks[0], ks[0] + 3 * len(ks), 3))
                w = len(ks)
                p = [16 * k + i for k in ks for i in range(16)]
                for t in late:
                    assert (
                        len(
                            {
                                (15808 + 128 * t + z) // 1024
                                for z in range(128)
                                if (15808 + 128 * t + z) % 1024 in p
                            }
                        )
                        == 1
                    )
                packets = []
                for row in range(12):
                    if (64 * row + r) % 3:
                        continue
                    cs = [(64 * row + k) // 3 for k in ks]
                    good = []
                    for b in range(65, 110):
                        gs = [(256 * b + c - 16768) // 11 for c in cs]
                        if 0 <= gs[0] == gs[-1] < 1024:
                            good.append(gs[0])
                    assert len(good) == 48 - 4 * w
                    packets.append(tuple(good))
                assert len(packets) == 4
                assert len(set(sum(packets, ()))) == 4 * (48 - 4 * w)
                yield (
                    a,
                    len(p),
                    sum(3 * i % 512 < 240 for i in p),
                    len(late),
                    tuple(packets),
                )


@cache
def high_bins(n, c, copies=1):
    weight = copies * (25 * n + 35 * c)
    mean = weight * MEAN
    shift = [(-mean) ** j for j in range(2 * K + 1)]

    def moment(t):
        x = (
            extra_cell(t - 32, copies)
            if t in (40, 48, 64)
            else squares(*subgroup(t), copies)
        )
        scaled = lambda s: tuple(z * s**i for i, z in enumerate(x))
        return mul(
            mul(sequence_power(scaled(25), n - c), sequence_power(scaled(60), c)), shift
        )

    prev = moment(32)
    out = []
    j = 33
    for t in (40, 48, 64) + tuple(t for t in CUTS if t > 64):
        v = moment(t)
        assert all(x >= y for x, y in zip(v, prev))
        out.append((j, tuple(x - y for x, y in zip(v, prev))))
        prev = v
        j = t + 1
    return tuple(out)


@cache
def charge(late, m, w, j):
    assert late >= 4 and m >= 4 and m % 2 == 0 and w in (1, 2, 3)
    if j in (41, 49):
        return Q(1, 2 ** (37 if j == 41 else 45))
    a = cost(late - late % 2, j) + cost(late + late % 2, j)
    d = Q(1, 1 << (a // 2)) * (Q(708, 1000) if a % 2 else 1)
    high = (1 << (16 * w)) * max(lazy(m // 2), Q(1, 1 << cost(m, 256)))
    mid = Q(1, 1 << (cost(m, 128) + cost(4, j - 256)))
    small = Q(1, 1 << cost(4, j - 128))
    return d * min(Q(1), high + mid + small)


@cache
def matrix(n, c, l, m):
    w = n // 16
    mean = (25 * n + 35 * c) * MEAN
    fac = [factorial(i) * Q(60, 25 * n + 35 * c) ** i for i in range(K + 1)]
    lowmats = []
    for up in (0, 1):
        L = low(n, c, up)
        lowmats.append(
            tuple(
                tuple(fac[i] * fac[j] * Q(L[i][j], B << 25) for j in range(K + 1))
                for i in range(K + 1)
            )
        )
    H = [Q(0)] * (2 * K + 1)
    previous = Q(1)
    for j, v in high_bins(n, c):
        pr = charge(l, m, w, j)
        assert pr <= previous
        previous = pr
        H = [s + pr * x for s, x in zip(H, v)]
    return lowmats[0], lowmats[1], tuple(x / mean**i for i, x in enumerate(H))


def decimal(x):
    return Decimal(x.numerator) / Decimal(x.denominator)


def proposals(L, H):
    A = [
        [decimal(L[i][j]) + (-1) ** (i + j) * decimal(H[i + j]) for j in range(K + 1)]
        for i in range(K + 1)
    ]
    P = []
    for i in range(K + 1):
        p = [Decimal(0)] * i + [Decimal(1)]
        for q in P:
            v = sum(x * y for x, y in zip(q, A[i]))
            for j, x in enumerate(q):
                p[j] -= v * x
        z = sum(x * y for x, y in zip(p, A[i]))
        assert z > 0
        P.append([x / z.sqrt() for x in p])
    return [tuple(round(x * 2**180) for x in p) for p in P[14:]]


def cost_poly(p, L, U, H):
    return sum(
        (x * y * (U[i][j] if x * y >= 0 else L[i][j]) + abs(x * y) * H[i + j])
        for i, x in enumerate(p)
        for j, y in enumerate(p)
    )


def eval_poly(p, x):
    z = 0
    for y in reversed(p):
        z = x * z + y
    return z


def tangent(p, x):
    value = eval_poly(p, x)
    slope = eval_poly(tuple(i * z for i, z in enumerate(p) if i), x)
    assert value > 0 and slope > 0
    left = Q((2**20 * (x - value / (2 * slope))) // 1, 2**20)
    assert all(
        sum(comb(i, j) * z * left ** (i - j) for i, z in enumerate(p) if i >= j) > 0
        for j in range(len(p))
    )


def ceiling(p, r, mean, bits):
    t = decimal(r) * (2**bits)
    a, b = mean // 4, 30 * mean
    while b > a + 1:
        x = (a + b) // 2
        v = eval_poly(p, Decimal(4 * x - mean) / Decimal(mean))
        if v > 0 and v * v >= t:
            b = x
        else:
            a = x
    return b


@cache
def price(n, c, l, m, bits):
    mean = (25 * n + 35 * c) * MEAN
    L, U, H = matrix(n, c, l, m)
    with localcontext() as ctx:
        ctx.prec = 124
        trials = []
        for p in proposals(U, H):
            r = cost_poly(p, L, U, H)
            assert r > 0
            u = ceiling(p, r, mean, bits)
            trials.append((u, len(p) - 1, p, r))
    u, h, p, r = min(trials)
    x = Q(4 * u - mean, mean)
    assert all(
        sum(comb(i, j) * v * x ** (i - j) for i, v in enumerate(p) if i >= j) > 0
        for j in range(h + 1)
    )
    tangent(p, x)
    assert eval_poly(p, x) ** 2 >= r * 2**bits
    return u, h


def verify():
    parts = list(spacings())
    assert len(parts) == 27 and sum(x[2] for x in parts) == 480
    assert rho**4096 < Q(1001, 1000)
    assert 2 * 708**2 >= 1000**2
    verify_binary(40, 37)
    verify_binary(48, 45)
    assert [cost(4, j) for j in (17, 25, 29)] == [13, 21, 25]
    for bits, limit, rms, fee in (
        (146, 397488, 724, 10),
        (144, 386236, 768, 40),
        (143, 380735, 790, 79),
        (141, 369978, 833, 313),
        (140, 364741, 854, 626),
        (138, 354548, 896, 2503),
    ):
        total = 0
        for a, n, c, l, _ in parts:
            u, h = price(n, c, l, 48 - n // 4, bits)
            if bits == 146:
                print(a, n, c, l, u, h, flush=True)
            total += u
        assert total <= limit * 256000
        assert Q(1001, 1000 * 2 ** (bits - 136)) + Q(1, 2 ** (30000 - 136)) < Q(
            fee, 10000
        )
        d = Q(limit, 10**6)
        m = Q(21200 * rms**2, 512 * 10**9)
        z = Q(605, 1000) - d - m
        assert z >= 0 and z * z >= 4 * d * m
        print(bits, total, ceil(Q(total, 256000)), rms, flush=True)


if __name__ == "__main__":
    verify()
