from fractions import Fraction as Q
from functools import cache
from math import comb, log2

from appellbound import MAX, SCALE, appell, generate, t
from dyadic import mul, rep, twice
from tiltedsource import POW, blocks, cost, raw, up
from triad import BUDGET, LIM, PRICE_FEE, TILT, independent, lower, powers, price_check

assert __debug__
DR = 5265
ZERO = 1680
STEP = Q(201, 200)
P = 30
PRICE = Q(71, 100 << 394)
LOW, HIGH = powers(STEP)


@cache
def moments(c):
    a = [sum((2 * (x - 8) ** 2 - 43) ** i for x in range(16)) for i in range(MAX + 1)]
    assert all(x % 16 == 0 for x in a)
    w = rep(tuple(x // 16 for x in a), 32)
    v = twice(w)
    z = mul(mul(w, v), mul(v, v))
    p = z
    for _ in range(c - 1):
        p = mul(z, p)
    return p


@cache
def cap(k):
    return t.certify(t.separate(k, (2, 2), 20), t.CUT[k], 19040 * k)


def squares(table, k):
    out = [1]
    for side in (False, True):
        c = k * (1 if side else 2)

        def price(r, paired=side):
            if not paired:
                return Q(1, 1 << cost(4, r))
            return Q(raw(20, r), SCALE << (2 * cost(2, r)))

        for i in range(1, MAX + 1):
            b = sum(table[r, c, i] * price(r) for r in blocks) * Q(1001, 1000)
            out.append(up(b.numerator, b.denominator) * (1 + side))
    return out


def probes(k, stride):
    for left in range(1, cap(k) + 1, stride):
        row = [1]
        for side in (False, True):
            c = k * (1 if side else 2)
            z = appell(moments(c), left * (1 if side else 2), MAX)
            ok = True
            for v in z[1:]:
                ok &= v >= 0
                row.append(v * v if ok else 0)
        yield row, HIGH[min(left + stride - 1, cap(k))]


OPTIONS = [
    (250, 1140),
    (340, 1115),
    (305, 1095),
    (210, 1120),
    (250, 1140),
    (215, 1150),
    (245, 1140),
    (210, 1140),
    (210, 1120),
    (230, 1145),
    (250, 1140),
    (210, 1140),
    (305, 1095),
    (210, 1120),
    (305, 1095),
]


def evaluate(m):
    price_check(P, Q(21, 100), PRICE, LOW, DR, ZERO)
    plane = independent(HIGH)
    B = max(
        PRICE * HIGH[9632 + 1024 - DR * (n - 9) + ZERO * e] * plane ** (n - 2 - e) / POW
        for n in LIM
        for e in (0, 1)
    )
    fee = (
        PRICE_FEE
        + Q(1, 1 << 162)
        + 2
        * sum(
            Q(sum(comb(len(g), k) for g in t.parts()), 1 << t.CUT[k]) for k in (1, 2, 3)
        )
    )
    W = Q()
    weight = Q()
    for ps, (f0, d0) in zip(t.parts(), OPTIONS, strict=True):
        f = Q(f0, 1000)
        d = Q(d0, 1000)
        w, b = lower(ps, P, f, d, False)
        print(len(ps), f0, d0, float(b))
        W += (
            w / b * sum(comb(3, k) * f ** (P * (3 - k)) * B**k * m[k] for k in range(4))
        )
        weight += w
    assert weight == 1
    R = Q(4, 5) * (BUDGET - fee)
    print(
        "fee",
        float(fee / TILT),
        "B",
        log2(float(B)),
        "W",
        float(W / TILT),
        "room",
        float(R / W),
        "bits",
        log2(float(R / W)),
    )
    assert fee * 2**136 < Q(21, 10000) and W * 2**136 < Q(236, 1000)
    return R / W


WEIGHTS = {
    1: {
        0: 1204,
        1: 17165,
        2: 41424,
        3: 41059,
        4: 26364,
        5: 12464,
        6: 4849,
        7: 1571,
        8: 460,
        9: 116,
        10: 29,
        11: 7,
        12: 3,
        13: 2,
        14: 2,
        15: 2,
        19: 2,
    },
    2: {
        0: 1122,
        1: 58104,
        2: 432112,
        3: 1200249,
        4: 1869673,
        5: 2012212,
        6: 1662689,
        7: 1125624,
        8: 650189,
        9: 329879,
        10: 149971,
        11: 62027,
        12: 23618,
        13: 8341,
        14: 2759,
        15: 855,
        16: 257,
        17: 68,
        18: 26,
        22: 144,
        96: 73,
    },
    3: {
        0: 1081,
        1: 154071,
        2: 2427114,
        3: 13355887,
        4: 38437276,
        5: 71999787,
        6: 99281945,
        7: 108580237,
        8: 98918143,
        9: 77618796,
        10: 53792711,
        11: 33510963,
        12: 19029529,
        13: 9972063,
        14: 4966611,
        15: 1914141,
        16: 1593594,
        20: 14506623677,
        92: 13616497946,
    },
}


def certificate(table, k):
    q = WEIGHTS[k]
    assert q[0] >= 1000 and all(w >= 0 for w in q.values())
    b = squares(table, k)
    assert len(b) == 1 + 2 * MAX and min(b) > 0
    for row, h in probes(k, 8):
        assert sum(w * row[i] * POW // b[i] for i, w in q.items()) >= 1000 * h
    return Q(sum(q.values()), 1000)


def geometry():
    for a, b in t.COHORTS:

        def pairs(p):
            return [
                ((1024 * i + p - 15808) // 128, (1024 * i + 512 + p - 15808) // 128)
                for i in range(24, 29)
            ]

        base = pairs(a)
        assert all(pairs(p) == base for p in range(a, b))
        assert len({j for ij in base for j in ij}) == 10
        assert all(68 <= i and j == i + 4 and j <= 108 for i, j in base)
        for omitted in range(5):
            kept = [base[(omitted + i) % 5] for i in range(1, 5)]
            for r in [0, 2]:
                for s in [0, 1]:
                    gap = 256 * (kept[r][s] - kept[r + 1][s]) % 11
                    assert 1 <= min(gap, 11 - gap) <= 3
    assert 1024 - 981 < 2 * 22 and 1024 - 981 < 3 * (36 - 19)
    assert Q(2**32, 2**32 - 99) ** 6144 < Q(1001, 1000)
    failure = 2 * sum(Q(1, 1 << b) for b in (179, 8191, 4700, 255, 16381))
    assert (5 * 4 + 30 * 2 * 2 * 20) * failure + Q(1, 1 << 30000) < Q(1, 1 << 162)


def verify():
    geometry()
    table = generate()
    bounds = [1, 147, 9600, 29000000]
    for k in (1, 2, 3):
        val = certificate(table, k)
        print(k, cap(k), float(val), log2(float(val)), flush=True)
        assert val <= bounds[k]
    assert evaluate(bounds) > Q(33, 10)


if __name__ == "__main__":
    verify()
