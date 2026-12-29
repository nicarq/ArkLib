from collections import Counter
from math import log

from e4 import fixedpow, fourier
from spectrum import spec

from terminal import F, Q, cache, ceil, mul

assert __debug__
classes = ((14, 14), (14, 8), (14, 4), (12, 4), (10, 4), (8, 4), (4, 4))
eps = F(638, 1000)


def up(x):
    return ceil(Q * x)


@cache
def fibers(k):
    vals = spec(128, 128 - k)

    def cost(n):
        return F(
            sum(h * n**i * 100 ** (128 - i) for i, h in enumerate(vals)),
            n**31 * 100**97,
        )

    return min(cost(n) for n in range(1, 101))


@cache
def probability(j):
    if not j:
        return Q
    dn, dp = classes[j - 1]
    total = 0
    for k in range(1, 129):
        d = dn if k > 64 else dp
        a, b = spec(128, k), spec(128, k - 1)
        w = [x - y for x, y in zip(a[:d], b[:d])]
        pairs = sum(x * y for i, x in enumerate(w) for y in w[: d - i])
        total += pairs * fibers(k) / (1 << (k - 1).bit_length())
    p = up(total / (2**98))
    print("tier", j, "log cost", log(Q) - log(p))
    return p


@cache
def gries(d):
    vals = [0]
    for i in range(128):
        vals.append(vals[-1] + ((d + (1 << i) - 1) >> i))
    return [max(i for i, v in enumerate(vals) if v <= n) for n in range(257)]


freq = {(0, 0): 1}
for j in range(64):
    w = F(1, 2) if j % 4 == 0 else F(1)
    gg = Counter()
    for (r, b), q in freq.items():
        for a in [0, 1, 2]:
            gg[r + a, b + (a == 2)] += q * (2 if a == 1 else 1) * w**a
    freq = gg


def tilt(st):
    return F(st, 10**6) * F(1025, 1024)


@cache
def profile(st, j):
    t = tilt(st)
    p0, p1, a0, a1 = fourier(2 * t)
    q0, q1, b0, b1 = fourier(t)
    assert q0 <= p0 and b0 <= a0 and 2 * q1 <= p1 and 2 * b1 <= a1
    assert a1 * p0 <= a0 * p1
    assert a0 <= 1 + F(1, 3000)
    small = fixedpow(a1 * p0 / (p1 * a0))
    decay = fixedpow(eps * p0 / a0)
    assert small[1] < Q and decay[1] < Q
    dn, dp = classes[j]
    gn = gries(dn)
    ga = gries(min(dn, dp))
    out = []
    for r in range(1, 129):
        scale = up((p1 / p0) ** r * a0**128)
        for isp in [False, True]:
            start = max(2, dp - r) if isp else max(1, dn - r)
            tot = 0
            for b in range(r // 2 + 1):
                if (2 * b == r) != isp or (r, b) not in freq:
                    continue
                mx = half = 0
                for a in range(start, 129):
                    m = min(a, r, ga[r + a], b + gn[r + a])
                    k = r - m
                    if k <= 128 - a:
                        val = small[k] * decay[a]
                        mx = max(mx, val)
                        if 2 * a >= 3 * start:
                            half = max(half, val)
                mx = (mx + half + 1) // 2
                tot += -(-(freq[(r, b)] * mx * scale) // (Q * Q))
            out.append((start, tot))
    return out


@cache
def fee(st, tt):
    prof = [profile(st, j) for j in tt]
    eta = F(1, 3000)
    cost = up((1 + eta) ** 48 - 48 * eta + 48 * eta**2)
    for row in zip(*prof):
        d = sum(a for a, _ in row)
        cost += min(mul(b, powers[d - a]) for a, b in row)
    return cost


powers = fixedpow(eps)
