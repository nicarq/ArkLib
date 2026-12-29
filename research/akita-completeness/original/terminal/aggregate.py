from itertools import product as tuples
from math import log

from l5 import (
    Counter,
    F,
    Q,
    cache,
    ceil,
    comb,
    density,
    donors,
    explow,
    expup,
    factorial,
    fixedpow,
    fourier,
    image,
    mgf,
    mul,
    powup,
    product,
)
from spectrum import spec

classes = (
    (22, 20),
    (20, 16),
    (18, 16),
    (18, 8),
    (16, 8),
    (14, 8),
    (12, 4),
    (10, 4),
    (8, 4),
    (4, 4),
)
eps = F(638, 1000)
charges = {
    68: F("12.85"),
    72: F("13.64"),
    76: F("14.44"),
    86: F("16.49"),
    80: F("15.26"),
    60: F("11.27"),
    46: F("8.60"),
    40: F("7.48"),
    38: F("7.10"),
}


def up(x):
    return ceil(Q * x)


def expower(x):
    assert isinstance(x, (int, F))
    x = F(x)
    assert x >= 0
    n = max(1, ceil(x))
    return powup(expup(F(x) / n), n)


def invexp(x):
    return -(-(Q**2) // explow(x))


def cube_root_up(x):
    a = 1 << ((x.bit_length() + 2) // 3)
    while True:
        b = (2 * a + x // (a * a)) // 3
        if b >= a:
            break
        a = b
    assert a**3 <= x < (a + 1) ** 3
    return a + 1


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
    p = up(total / (comb(128, 31) * F(".7115")))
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
    return F(st, 10**6) * (1 + F(1, 4096) * (1 + F(25, 3)))


@cache
def profile(st, j):
    t = tilt(st)
    p0, p1, a0, a1 = fourier(2 * t)
    q0, q1, b0, b1 = fourier(t)
    assert q0 <= p0 and b0 <= a0 and 2 * q1 <= p1 and 2 * b1 <= a1
    assert a1 * p0 <= a0 * p1
    assert a0 <= 1 + F(1, 5000)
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


def check_variance():
    v = F("93434.25")
    assert sum((F(x * x) - F("341.5")) ** 2 for x in range(-32, 32)) == 64 * v
    f = [F(((i + 32) % 64 - 32) ** 2) - F("341.5") for i in range(64)]
    g = [(x - y) / 2 for x, y in zip(f, f[32:] + f[:32])]
    assert sum((1 + (-1) ** i) * x * x for i, x in enumerate(g)) / 64 == 88064 < v
    for e, k in [(eps, 1), (F(".214"), 3)]:
        x = F(314 * k, 6400)
        assert 32 * e * (x - x**3 / 6) > 1
    assert F(339, 2) * 31 - 31**2 < 2 * sum((31 - j * j) ** 2 for j in range(1, 6))
    assert 31 - 4 * 4 > 0 and 2 * (13 + F(351, 2**48)) ** 2 < 339
    assert eps**22 * 512**2 < 14
    for s in range(1, 11):
        for q in range(32 - s):
            r = abs(31 - s - 2 * q)
            if r > 29:
                continue
            z = eps ** (2 * s) * sum(
                F(".214") ** j for j in (q, 31 - s - q) if j <= 2 * s
            )
            assert z <= F(".168") and z * v <= 14 + v * r * r / 5000
            if s >= 4 or r == 0:
                assert z * v <= 14 + v * r * r * F(375, 10**7)
    assert 224 * F("682.5") * eps**31 < 1
    for n, limit in enumerate([74000000, 46000000, 41000000], 1):
        even = F(1, 4) + 2 * 512 * F("170.5") * eps**31
        odd = F(".168") ** (n - 1) * (127 * 14 + v * (31 * F(339, 2) - 31**2) / 5000)
        assert 416 * (v + eps**31 * F("682.5") ** 2 + 127 * even + odd) < limit
        odd = F(".168") ** (n - 1) * (
            127 * 14 + v * (31 * F(339, 2) - 31**2) * F(375, 10**7)
        )
        assert (
            416 * (v + eps**31 * F("682.5") ** 2 + 127 * even + odd)
            < [0, 46, 41, 41][n] * 10**6
        )


@cache
def fallback(st, n, improved):
    t = tilt(st)
    v = ([0, 46, 41, 41] if improved else [0, 74, 46, 41])[n] * 10**6
    cap = 76000 if n == 1 else 77000
    beta = F(860 if n == 1 else 900, 10**6)
    assert beta > t
    factors = []
    for w, c in [(1, 32), (2, 96)]:
        term = max(
            -(
                -sum(
                    expower(beta * w * (32 - abs(x)) ** 2)
                    for x in range(-16 + p, 16, 2)
                )
                // 16
            )
            for p in [0, 1]
        )
        factors.append(powup(term, c))
    m = F("341.5") * 224
    tail = mul(product(factors), invexp(beta * m + (beta - t) * cap))
    num = up(1 + t + F(v, cap**2) * (F(expower(t * cap), Q) - 1 - t * cap)) + tail
    denom = Q
    for w, c in [(1, 32), (2, 96)]:
        term = (
            sum(
                sum((w * t * x * x) ** i / factorial(i) for i in range(12))
                for x in range(-32, 32)
            )
            / 64
        )
        denom = denom * (term**c) // 1
    return -(-num * expower(t * m) // denom)


powers = fixedpow(eps)


@cache
def fee(st, tt):
    prof = [profile(st, j) for j in tt]
    eta = F(1, 5000)
    cost = up((1 + eta) ** 48 - 48 * eta + 48 * eta**2)
    for row in zip(*prof):
        d = sum(a for a, _ in row)
        cost += min(mul(b, powers[d - a]) for a, b in row)
    return min(cost, fallback(st, len(tt), min(tt) <= 7))


@cache
def branch(st, tt, face, early):
    count, pen = donors(face, early, True)
    return product(
        [up(pen)]
        + [
            powup(fee(st, tuple(sorted(tt[i] for i in subset))), n)
            for subset, n in count.items()
        ]
    )


@cache
def terminal_fee(st, tt, choice):
    if choice == "none":
        return branch(st, tt, 0, False)
    vals = [
        max(
            branch(st, tt, j, b)
            for b in [False, True]
            if choice == "worst" or b == (choice == "early")
        )
        for j in [4, 5, 6]
    ]
    return cube_root_up(vals[0] * vals[1] * vals[2])


@cache
def baseline(st, charge, ref=8, H=47009140):
    s = F(st, 10**6)
    t = tilt(st)
    h = F(3, 25)
    den = explow(s * (H - 2 * (1 + h) * 776026197 / 4096))
    terms = [powup(up(density), 128 * (96 + 56 + ref)), expower(charge)]
    for w, c in [(1, 32), (2, 96)]:
        terms.extend(
            [
                powup(mgf(w * t, range(-32, 32)), 256 * c),
                powup(image(w * s), (56 + ref) * c),
            ]
        )
    return -(-Q * product(terms) // den)


def run(sts, choice, drop=0, lev=8, H=47009140):
    summaries = []
    count = Counter()
    for tt in tuples(range(len(classes)), repeat=3):
        prob = product([probability(j) for j in tt])
        data = min(
            (
                mul(
                    terminal_fee(st, tt, choice),
                    baseline(
                        st,
                        max(0, charges[st] - F(st * drop, 10**6)) if lev else 0,
                        lev,
                        H,
                    ),
                ),
                st,
            )
            for st in sts
        )
        count[data[1]] += 1
        summaries.append((mul(prob, data[0]), tt, data[1]))
    total = sum(t[0] for t in summaries)
    print(
        "budget",
        choice,
        sts,
        drop,
        lev,
        H,
        "counts",
        dict(count),
        "exponents",
        *[round(log(Q) - log(total * price), 6) for price in [40, 4096]],
        flush=True,
    )
    print(
        "largest",
        [
            (round(log(Q) - log(t[0] * 40), 3), t[1], t[2])
            for t in sorted(summaries, reverse=True)[:4]
        ],
        flush=True,
    )
    return total


if __name__ == "__main__":
    assert __debug__
    check_variance()
    total = run((40, 60, 80), "worst")
    assert total * 4096 * expower(F("96.99")) < Q**2
    assert total * 40 * expower(F("101.62")) < Q**2
    p = run((40, 60, 80), "none", lev=0, H=43652000)
    assert p * 4096 * expower(96) < Q**2
    p = run((40, 60, 80), "none", lev=0, H=43594000)
    assert p * 40 * expower(96) < Q**2
