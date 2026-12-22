import sys
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement, permutations, product
from math import ceil, comb, log

from quarter import BANDS, C, R, cap, exp_minus, feature, norm, up

assert __debug__


@cache
def weights(a):
    out = Counter()
    for v in permutations(a):
        for signs in product((-1, 1), repeat=4):
            point = tuple(e * u for e, u in zip(signs, v))
            out[feature(point)] += 1
    assert all(k == cap(a) for k, _, _ in out)
    assert sum(out.values()) == 384
    return out


def keys(K):
    return sorted(
        [
            v
            for v in combinations_with_replacement(range(K // 16 + 1), 4)
            if norm(v) > 0 and cap(v) <= K
        ],
        key=lambda v: (norm(v), max(v), v),
    )


@cache
def rows():
    groups = {}
    left = 2**98
    k = 31
    for n in range(127, 0, -1):
        if k >= 1 and 0 < comb(n, k) <= left:
            groups[n] = k
            left -= comb(n, k)
            k -= 1
    assert left == 0 and tuple(groups)[:3] == (126, 122, 121)
    level = [(0, 0)]

    def coeff(n, j):
        k = groups[n]
        return sum(
            (-1) ** u * comb(j, u) * comb(n - j, k - u) for u in range(min(j, k) + 1)
        )

    for n in range(121):
        nxt = [[] for _ in range(n + 2)]
        for j, pair in enumerate(level):
            for b in range(2):
                nxt[j + b].extend(
                    coeff(n, j) + (1 - 2 * b) * t if n in groups else t for t in pair
                )
        level = [(min(s), max(s)) for s in nxt]
    out = []
    for h, pair in enumerate(level):
        for a, b, j, d in product(range(2), range(2), range(4), range(2)):
            k = h + a + b + j
            L = coeff(126, k)
            M = coeff(122, h + a)
            N = coeff(121, h)
            z = [
                L + (1 - 2 * d) * (M + (1 - 2 * b) * (N + (1 - 2 * a) * x))
                for x in pair
            ]
            out.append(((h, a, b, j, d), min(z), max(z)))
    return out


UPROFILES = [
    (509, 540, 540, 635, 770),
    (510, 570, 570, 700, 800),
    (510, 600, 600, 800, 850),
]
P = 10**6


@cache
def upper_shape(profile):
    r = [Q(a, 1000) for a in profile]
    m = Q(0)
    for (j, a, b, q, d), l, u in rows():
        h = j + a + b + q
        if h > 63:
            assert Q(max(-l, u), 2**98) <= Q(617, 1000) ** (126 - h)
            continue
        f = r[0] ** j * r[1] ** a * r[2] ** b * r[3] ** q * r[4] ** d
        v = Q(max(-l, u), 2**98)
        if f == 1:
            assert v == 1
        else:
            m = max(m, (v - f) / (1 - f))
    assert 0 < m < 1
    return ceil(P * m)


@cache
def exact_signed():
    ans = []
    D = {k: (l, u) for k, l, u in rows()}
    for (j, a, b, q, d), (l, u) in D.items():
        h = j + a + b + q
        if d or h > 63:
            continue
        t, v = D[j, a, b, q, 1]
        assert l + v == u + t
        ans.append((h, l, v, u, t))
    return ans


@cache
def lower_shape(n, base):
    r = Q(n, 1000)
    p = Q(base, 1000)
    α = β = Q(0)
    for h, l, v, u, t in exact_signed():
        for g in (0, p):
            y = Q(min((1 - g) * l + g * v, (1 - g) * u + g * t), 2**98)
            f = r**h * (1 - (1 - r) * g)
            if f == 1:
                assert y == 1
            else:
                α = max(α, (f - y) / (1 - f))
    α = Q(ceil(α * P), P)
    assert (1 + α) * r**64 <= α
    for h, l, v, u, t in exact_signed():
        f = r ** (h + 1)
        β = max(β, ((1 + α) * f - α - Q(t, 2**98)) / (1 - p))
    return int(P * α), ceil(P * β)


D = 10**8
QQ = (410, 440, 470, 485, 495)
SS = UPROFILES + [(509, 525, 525, 610, 764)]


@cache
def exponent(k, r, top):
    def h(t, s):
        return 2000 * R - (1000 - r) * (R - C[t] - s)

    if top:
        a = int(min(-log(h(t, 1) / (2000 * R)) * D / t**2 for t in range(1, k + 1)))
        while any(2000 * exp_minus(a * t * t, D)[0] < h(t, 1) for t in range(1, k + 1)):
            a -= 1
        assert all(
            2000 * exp_minus(a * t * t, D)[0] >= h(t, 1) for t in range(1, k + 1)
        )
    else:
        a = ceil(max(-log(h(t, -1) / (2000 * R)) * D / t**2 for t in range(1, k + 1)))
        while any(
            2000 * exp_minus(a * t * t, D)[1] > h(t, -1) for t in range(1, k + 1)
        ):
            a += 1
        assert all(
            2000 * exp_minus(a * t * t, D)[1] <= h(t, -1) for t in range(1, k + 1)
        )
    assert 0 < a < 20000
    return a


def direct(k):
    if k >= 64:
        return 0
    p = Q(54408, 224000)
    a = ceil(max(-log((C[t] - 1) / R) * D * float(p) / t**2 for t in range(1, k + 1)))
    while any(
        exp_minus(a * t * t * p.denominator, D * p.numerator)[1] > C[t] - 1
        for t in range(1, k + 1)
    ):
        a += 1
    return a


def settings(K, f):
    print(K // 16, len(SS), len(QQ) * 2, file=f)
    for k in range(16, K + 1, 16):
        print(k, direct(k), file=f)
        for prof in SS:
            a, b, c, d, e = [exponent(k, r, True) for r in prof]
            assert a >= b >= c >= d >= e > 0
            print(upper_shape(prof), a, b, c, d, d, d, e, 0, file=f)
        for r in QQ:
            b = exponent(k, r, False)
            for base in [500, 600]:
                α, β = lower_shape(r, base)
                v = max(
                    Q(0),
                    max(
                        (Q(R - C[t] + 1, 2 * R) - Q(base, 1000)) / (t * t)
                        for t in range(1, k + 1)
                    ),
                )
                print(b, α, ceil(β * v * R / 112), file=f)
    for t in range(129):
        print(exp_minus(383 * 126 * (R + C[t] - 1), 2000 * R)[1], file=f)
    for j in range(4):
        for i in range(256):
            print(*exp_minus(i << (8 * j), D), file=f)


def bins(tight=1):
    for a, b, w in BANDS:
        step = (
            500
            if b <= 8250
            else 125
            if b <= 16000
            else 250
            if b <= 26000
            else 500
            if b <= 40000
            else 1000
            if b <= 80000
            else 5000
        )
        if tight == 2 and 8250 < b <= 40000:
            step = max(50, step // 2)
        for u in range(a, b, step):
            v = min(b, u + step)
            increments = (
                (50, 20, 10, 5, 2)
                if b <= 8250 or a >= 100000
                else (25, 10, 5, 2, 1)
                if tight == 1
                else (10, 5, 2, 1, 1)
            )
            l = 0
            for h, d in zip((400, 600, 680, 700, 708), increments):
                for x in range(l, h, d):
                    if u * x <= 245760000:
                        yield u, v, x, min(h, x + d), w
                l = h


def export(K, tight):
    m = keys(K)
    features = sorted({z for k in m for z in weights(k)})
    bins0 = list(bins(tight))
    with open(f"phase-{K}-{tight}.in", "w") as f:
        print(len(m), len(features), len(bins0), file=f)
        print(*(v for k in m for v in k), file=f)
        print(*C, file=f)
        for z in features:
            print(*z, file=f)
        for k in m:
            p = weights(k)
            print(
                len(p),
                *(v for z, w in p.items() for v in (features.index(z), w)),
                file=f,
            )
        settings(K, f)
        for u, v, r, s, w in bins0:
            print(u, v, r, s, *[up(x, 224) for x in w], file=f)
    print(len(m), len(features), len(bins0))


if __name__ == "__main__":
    export(*map(int, sys.argv[1:]))
