import sys
from fractions import Fraction as F
from math import ceil, comb, prod
from pathlib import Path

q = 2**32 - 99
R = 10**9


def w(a):
    x = F(7 * a * a, 75000)
    t = z = F(1)
    for j in range(1, 17):
        t *= x / j
        z += t
    z += t * x / 17 / (1 - x / 18)
    return ceil(z * R)


wt = [w(i) for i in range(65)]


def merge(a, b):
    return [
        sum(comb(k, j) * a[j] * b[k - j] for j in range(k + 1)) for k in range(len(a))
    ]


def pow_mom(a, n):
    if n == 1:
        return a
    b = pow_mom(a, n // 2)
    c = merge(b, b)
    return c if n % 2 == 0 else merge(c, a)


def calc(p):
    from collections import Counter

    sing = Counter(wt[abs(i)] for i in range(-32, 32))
    pair = Counter(
        wt[abs(i + j)] + wt[abs(i - j)] for i in range(-32, 32) for j in range(-32, 32)
    )

    def mom(a):
        return [sum(n * x**j for x, n in a.items()) for j in range(31 * p + 1)]

    m = merge(pow_mom(mom(sing), 32), pow_mom(mom(pair), 48))
    return [F(m[31 * i], m[0] * (128 * R) ** (31 * i)) for i in range(p + 1)]


p = 12
a = calc(p)
FINE = 10**14
upper = ceil(a[1] * FINE)
center = {}
for l in range(4):
    norm = [(v / a[1] ** j) ** l for j, v in enumerate(a)]
    row = merge(norm, [(-1) ** j for j in range(p + 1)])
    center[l] = [ceil(abs(y) * FINE) for y in row]
    print(l, center[l], flush=True)


def envelope(src, cut=250000):
    Y = [
        F(sum(wt[abs(x)] for x in src[i : i + 128]), 128 * R) ** 31
        for i in range(0, len(src), 128)
    ]
    top = F(32 * wt[2] + 48 * (wt[4] + R), 128 * R) ** 31
    t = [j % 128 for j in range(565, 896, 6)]
    assert len(set(t)) == 56
    b = []
    for j in range(128):
        s = prod(Y[j:560:128])
        l = 7 - len(Y[j:560:128]) - (j in t)
        b.append((ceil(s * (F(upper, FINE) ** l) * (top if j in t else 1)), l))
    return b


def prob(b, cut):
    y = [1] + [0] * p
    for x, l in b:
        z = [c * (x**j) for j, c in enumerate(center[l])]
        y = [ceil(F(v, FINE)) for v in merge(y, z)]
    margin = 128 * cut - sum(x for x, l in b)
    return [
        min(1, F(y[i], margin**i) * (F(2**32, q) ** 7168)) if margin > 0 else 1
        for i in range(2, p + 1, 2)
    ]


def major(mu, B, cut=250000, nsq=None):
    K = [max(x[i] for x in center.values()) for i in range(p + 1)]
    y = [1]
    for r in range(1, p + 1):
        y.append(
            ceil(
                F(
                    sum(
                        comb(r - 1, i - 1)
                        * K[i]
                        * y[r - i]
                        * B ** (i - 2)
                        * (nsq or 128 * mu * B)
                        for i in range(2, r + 1)
                    ),
                    FINE,
                )
            )
        )
    return [
        ceil(F(y[i] * 10**9, (128 * (cut - mu)) ** i) * F(1001, 1000))
        for i in range(2, p + 1, 2)
    ]


def en(p):
    a = [sum((2 * x * x - 683) ** i for x in range(-32, 32)) for i in range(p + 1)]
    z = merge(
        pow_mom(a, 32 * 280), pow_mom([x * 2**i for i, x in enumerate(a)], 48 * 280)
    )
    return [F(t, z[0] * 2**i) for i, t in enumerate(z)]


def test(p, cap):
    m = en(p)
    diff = 47009140 - 224 * 4 * 56 - 224 * 280 * F(683, 2) - cap
    return [ceil(F(1001, 1000) * m[i] / diff**i * 10**9) for i in range(2, p + 1, 2)]


if __name__ == "__main__":
    assert __debug__
    assert F(2**32, q) ** 7168 < F(1001, 1000)
    charged = major(181000, 1400000, nsq=10**13)
    ene = test(12, 23500000)
    print("Z and E tail bounds in billionths", charged, ene)
    print("combined in billionths", *[x + y for x, y in zip(charged, ene)])
    for path in sys.argv[1:]:
        rows = []
        for f in Path(path).glob("iid*/L5_n0_input.i8"):
            x = memoryview(f.read_bytes()).cast("b")[: 560 * 128]
            b = envelope(x)
            rows.append(
                (
                    sum(t * t for t in x),
                    ceil(F(sum(z for z, l in b), 128)),
                    max(z for z, l in b),
                    sum(z * z for z, l in b),
                    ceil(10**12 * prob(b, 250000)[-1]),
                )
            )
        assert len(rows) == 48
        bounds = [max(x) for x in zip(*rows)]
        assert all(
            x <= y for x, y in zip(bounds, (23500000, 181000, 1400000, 10**13, 3200))
        )
        print(
            "batch, E, mean, max, sum of squares and priced Z bound in trillionths",
            path,
            *bounds,
        )
