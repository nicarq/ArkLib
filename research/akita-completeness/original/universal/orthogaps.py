from collections import Counter
from decimal import localcontext
from fractions import Fraction as Q
from functools import cache
from math import ceil

import ortholow as o

assert __debug__


@cache
def order(m):
    p = max(o.lazy(m // 2), Q(1, 1 << o.cost(m, 256)))
    b = (p.denominator // p.numerator).bit_length() - 1
    assert p * 2**b <= 1
    return b


@cache
def first(b, t):
    return next((Q(1, m) for m in range(8, 60, 2) if order(m) >= b + 16 * t), Q(0))


@cache
def score(w, lost):
    tops = tuple(sorted([((8 * u) % 11 + 8 * w) // 11 for u in range(12 - w)] * 4))
    active = tops[lost:]
    if len(active) < 8:
        return 0
    return next(
        (b for b in range(210, 0, -1) if sum(first(b, t) for t in active) >= 1), 0
    )


@cache
def highpart(w, u, r):
    b = score(w, u)
    if b < 64:
        return None

    def pay(z):
        return (
            Q(1, 2**b) + Q(1, 2 ** (121 + o.cost(z, 129))) + Q(1, 2 ** o.cost(z, 257))
        )

    z = pay(r - r % 2) * pay(r + r % 2)
    d = (z.denominator // z.numerator).bit_length() - 1
    assert z * 2**d <= 1
    return d


@cache
def guarantee(w, h, y):
    d = 100000
    for a in range(y // 4 + 1):
        for b in range(a, (y - a) // 3 + 1):
            for c in range(b, (y - a - b) // 2 + 1):
                u = (h + a, h + b, h + c, h + y - a - b - c)
                v = []
                for r in (2, 3, 4):
                    x = [highpart(w, t, r) for t in u[:r]]
                    if None not in x:
                        v.append(sum(x) // (2 * r))
                d = min(d, max(v, default=0))
    return d


@cache
def special_price(l, j):
    if j in (41, 49):
        return Q(1, 2 ** (37 if j == 41 else 45))
    a = o.cost(l - l % 2, j) + o.cost(l + l % 2, j)
    d = Q(1, 1 << (a // 2)) * (Q(708, 1000) if a % 2 else 1)
    if j >= 385:
        return d
    return d * min(
        1,
        Q(1, 2**64)
        + Q(1, 2 ** (121 + o.cost(2, j - 256)))
        + Q(1, 2 ** o.cost(2, j - 128)),
    )


@cache
def mats(n, c, l):
    mean = (25 * n + 35 * c) * o.MEAN
    fac = [o.factorial(i) * Q(60, 25 * n + 35 * c) ** i for i in range(o.K + 1)]
    out = []
    for up in (0, 1):
        L = o.low(n, c, up)
        out.append(
            tuple(
                tuple(fac[i] * fac[j] * Q(L[i][j], o.B << 25) for j in range(o.K + 1))
                for i in range(o.K + 1)
            )
        )
    for half in (False, True):
        H = [Q()] * (2 * o.K + 1)
        for j, v in o.high_bins(n, c):
            if (j >= 385) != half:
                continue
            p = special_price(l, j)
            H = [s + p * x for s, x in zip(H, v)]
        out.append(tuple(x / mean**i for i, x in enumerate(H)))
    return out


@cache
def profiles(n, c, l):
    assert 2 <= l <= 6
    vals = mats(n, c, l)
    X, Y, A, B = vals
    out = []
    with localcontext() as ctx:
        ctx.prec = 124
        for b in (174, 151, 127, 105):
            H = [a + x * Q(1, 1 << b) for a, x in zip(A, B)]
            for p in o.proposals(Y, H):
                z = o.cost_poly(p, X, Y, A)
                t = sum(
                    abs(x * y) * B[i + j]
                    for i, x in enumerate(p)
                    for j, y in enumerate(p)
                )
                out.append((p, z, t))
    return out


@cache
def local(n, c, l, b, bits):
    assert b >= 64
    mean = (25 * n + 35 * c) * o.MEAN
    with localcontext() as ctx:
        ctx.prec = 124
        trials = []
        for p, r, t in profiles(n, c, l):
            v = r + t / (1 << b)
            assert v > 0
            u = o.ceiling(p, v, mean, bits)
            trials.append((u, len(p) - 1, p, v))
    u, k, p, v = min(trials)
    x = Q(4 * u - mean, mean)
    assert all(
        sum(o.comb(i, j) * z * x ** (i - j) for i, z in enumerate(p) if i >= j) > 0
        for j in range(k + 1)
    )
    o.tangent(p, x)
    assert o.eval_poly(p, x) ** 2 >= v * 2**bits
    return u


def validate_counts():
    parts = list(o.spacings())
    for a, n, c, l, ps in parts:
        assert len(ps) == 4
        for g in ps:
            assert len(g) == 48 - n // 4
    cnt = Counter(g for a, n, c, l, ps in parts for z in ps for g in z)
    assert max(cnt.values()) <= 5
    for t in range(65, 109):
        lost = {
            g
            for g in range(1024)
            if (16768 + 11 * g) // 256 == (16778 + 11 * g) // 256 == t
        }
        assert len(lost) >= (11 if t == 65 else 22)
        for a, n, c, l, p in parts:
            assert all(len(lost.intersection(row)) <= 1 for row in p)
    for w in (1, 2, 3):
        for c in range(257 - w):
            offsets = []
            for b in range(65, 110):
                g, u = divmod(256 * b + c - 16768, 11)
                if 0 <= g < 1024 and u + w <= 11:
                    offsets.append(u)
            assert sorted(offsets) == sorted(list(range(12 - w)) * 4)
    return parts


@cache
def options(w, h, end):
    v = []
    prev = None
    for y in range(end + 1):
        b = guarantee(w, h, y)
        if b != prev:
            v.append((y, b))
        prev = b
    return tuple(v)


@cache
def cover():
    parts = validate_counts()
    W = []
    for g in range(1024):
        row = []
        for i, (_, n, c, l, p) in enumerate(parts):
            if any(g in z for z in p):
                row.append(i)
        assert sum(parts[i][1] // 16 for i in row) <= 11
        W.append(tuple(row))
    return tuple(set(W))


def compute(parts, missing, bits, vs=(1, 2, 3)):
    rates = [vs[n // 16 - 1] for a, n, c, l, p in parts]
    pr = max(sum(rates[i] for i in row) for row in cover())
    costs = []
    assert missing <= 76
    for h in range(4):
        spare = missing - max(0, 22 * h - 11)
        if spare < 0:
            continue
        groups = {a: [] for a in range(8)}
        for i, (a, n, c, l, _) in enumerate(parts):
            mat = []
            for lost in range(h + 1):
                values = [
                    (y * rates[i], local(n, c, l - lost, b, bits))
                    for y, b in options(n // 16, h, spare)
                ]
                mat.append(values)
            groups[a].append(mat)

        def bill(rate, groups=groups, h=h, spare=spare):
            dp = {0: 0}
            for matrices in groups.values():
                choices = [
                    sum(max(price - y * rate for y, price in m[lost]) for m in matrices)
                    for lost in range(h + 1)
                ]
                dp = {
                    x: max(
                        dp[x - lost] + choices[lost]
                        for lost in range(x + 1)
                        if x - lost in dp
                    )
                    for x in range(h + 1)
                }
            return dp[h] + rate * pr * spare

        u, v = 0, 10**10
        while u < v:
            m = (u + v) // 2
            if bill(m + 1) < bill(m):
                u = m + 1
            else:
                v = m
        costs.append(bill(u))
    return costs


def run():
    parts = validate_counts()
    assert o.rho**4096 < Q(1001, 1000)
    assert o.cost(8, 128) >= 121 and 2 * 708**2 >= 1000**2
    assert [o.cost(2, j) for j in (17, 25, 29)] == [13, 21, 25]
    o.verify_binary(40, 37)
    o.verify_binary(48, 45)
    for l in range(2, 7):
        for e in (64, 173):
            prev = Q(1)
            for j, _ in o.high_bins(16, 0):
                v = special_price(l, j) * Q(1, 1 << e if j >= 385 else 1)
                assert v <= prev
                prev = v
    vs = [(1, 2, 3), (0, 1, 2), (1, 1, 1), (2, 3, 4), (1, 2, 2)]
    for bits, miss, limit, rms, price in (
        (139, 76, 396463, 728, 1252),
        (138, 76, 390268, 752, 2503),
        (141, 64, 397888, 722, 313),
        (142, 55, 400246, 713, 157),
        (144, 40, 399429, 716, 40),
        (143, 40, 393526, 739, 79),
        (146, 16, 399619, 715, 10),
        (146, 0, 393304, 740, 10),
        (143, 0, 376702, 806, 79),
        (140, 0, 360919, 870, 626),
        (138, 0, 350854, 911, 2503),
    ):
        trials = [compute(parts, miss, bits, v) for v in vs]
        z = [min(x) for x in zip(*trials)]
        d = Q(ceil(Q(max(z), 256000)), 10**6)
        for r in range(2000, -1, -1):
            m = Q(21200 * r * r, 512 * 10**9)
            gap = Q(605, 1000) - d - m
            if gap >= 0 and gap * gap >= 4 * d * m:
                break
        fee = ceil(
            10000 * (Q(1001, 1000 * 2 ** (bits - 136)) + Q(1, 2 ** (30000 - 136)))
        )
        assert d == Q(limit, 10**6) and r == rms and fee == price
        print(bits, 1024 - miss, [ceil(Q(x, 256000)) for x in z], r, fee, flush=True)


if __name__ == "__main__":
    run()
