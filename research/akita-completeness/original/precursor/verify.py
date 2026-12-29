import hashlib
import itertools
import sys
from fractions import Fraction as F
from math import ceil, comb, factorial
from pathlib import Path

from column import A, C, D, intervals, norm_bounds, up

Q = 2**32 - 99
P0 = F(2812, 10**5)
G = F(9927, 10**4)
W = 4096 * G * P0
S = 10**140
rho = F(1001, 1000)
assert F(2**32, Q) ** 7168 < rho
assert F(464, 1000) / F(33, 2) > P0 and (P0 - F(57, 10000)) * G > F(1, 45)
assert F(44, 45) ** 4096 < F(1, 2**132)


def powers(x, m):
    return [ceil(S * (x / P0) ** k * D ** comb(k, 2)) for k in range(m + 1)]


def merge(a, b):
    return [
        up(sum(comb(k, i) * a[i] * b[k - i] for i in range(k + 1)), S)
        for k in range(len(a))
    ]


def compare(mu, B, m=52):
    a = [S] + [0] * m
    v = powers(B, m)
    for _ in range(mu // B):
        a = merge(a, v)
    a = merge(a, powers(mu % B, m))
    h = sum(F(W**i, factorial(i)) for i in range(301))
    cost = rho * (
        sum(F(a[i], S) * W**i / factorial(i) for i in range(m)) / h + F(a[m], S)
    )
    tail = rho * F(a[m], S) * (P0 / F(57, 10000)) ** m
    return cost, tail


def energy(known, missing=0):
    u = F(10001, 10000)
    m = 47009140 - known - 56 * 224 * 4 - 10240 * missing
    assert m > 0 and u**10000 > F(2718, 1000)
    w = [
        F(ceil(10**25 * sum(u ** (j * x * x) for x in range(-32, 32)) / 64), 10**25)
        for j in (1, 2)
    ]
    mgf = w[0] ** 32 * w[1] ** 96
    return rho * (mgf**280 / F(2718, 1000) ** (m // 10000))


def expo(x):
    return (
        x.denominator.bit_length()
        - x.numerator.bit_length()
        - (
            x.numerator << (x.denominator.bit_length() - x.numerator.bit_length())
            >= x.denominator
        )
    )


def check():
    for known in (23500000, 24000000, 24500000):
        print("energy upper 2^-", known, expo(energy(known)), flush=True)
    for a, b in (
        (3300, 235),
        (3500, 250),
        (3700, 250),
        (3800, 250),
        (3500, 300),
        (3500, 270),
    ):
        total, tail = compare(F(a, 10**6), F(b, 10**6))
        print("profile, total and .0057 tail upper 2^-", a, b, expo(total), expo(tail))
        if (a, b) == (3300, 235):
            assert total + energy(23500000) < F(1, 2**144) and tail < F(1, 2**27)
        if (a, b) == (3800, 250):
            assert total + energy(24000000) < F(1, 2**136) and tail < F(1, 2**17)


def anatomy(j):
    top = int(j in {t % 128 for t in range(565, 896, 6)})
    n = 4 + (j < 48)
    l = 7 - top - n
    assert l in (1, 2, 3) and n == len(range(j, 560, 128))
    return top, n, l


def weight(j, e):
    top, n, l = anatomy(j)
    return sum(
        C[g][l] * (1 + A[g] * F(e, 128 * n)) ** (31 * n) * (1 + 7 * A[g]) ** (31 * top)
        for g in range(2)
    )


def inspect(f):
    data = f.read_bytes()
    assert len(data) == 896 * 128
    src = memoryview(data).cast("b")[: 560 * 128]
    energy = [sum(t**2 for t in src[128 * i : 128 * (i + 1)]) for i in range(560)]
    assert max(map(abs, src)) <= 64
    b = [ceil(10**12 * weight(j, sum(energy[j:560:128]))) for j in range(128)]
    return sum(energy), sum(b), max(b), hashlib.sha256(data).hexdigest()


def recordings(paths):
    for path in paths:
        files = sorted(Path(path).glob("iid*/L5_n0_input.i8"))
        d = [inspect(f) for f in files]
        assert len(d) == 48
        bounds = [max(x) for x in list(zip(*d))[:3]]
        assert all(x <= y for x, y in zip(bounds, [23500000, 3300000000, 235000000]))
        print(
            "recordings",
            path,
            len(d),
            "known E, sum and largest price in trillionths",
            *bounds,
        )


def condition(h, d, g, l, beta):
    for a, b in itertools.pairwise(intervals):
        for r in range(a, b + 1):
            lhs = F(h[a], 10**19) ** (a * (b - r)) * F(h[b], 10**19) ** (b * (r - a))
            rhs = ((C[g][l] * beta**d) ** r * D ** comb(r, 2)) ** (b - a)
            if lhs > rhs:
                return False
    return True


def verify():
    labels = set()
    for d, g, l, h in norm_bounds():
        labels.add((d, g, l))
        assert set(h) == set(intervals)
        assert condition(h, d, g, l, F(110 if l == 1 else 109, 100))
    assert labels == {
        (d, g, l) for d in range(7) for g in range(2) for l in range(1, 4)
    }
    for s in range(56):
        js = [(560 + 6 * s + k) % 128 for k in range(5)]
        assert len(set(js)) == 5 and sum(j % 2 for j in js) == 2
        assert all(anatomy(j)[2] >= 2 for j in js if j % 2 == 0)
    print("verified moment tables for every deletion multiplicity through six")
    e = energy(24000000)
    for d in range(7):
        h = F(109, 100) ** d
        mu = (
            F(33, 10000)
            + 3 * F(235, 10**6) * (h - 1)
            + 2 * F(10, 10**6) * (F(11, 10) ** d - 1)
        )
        b = F(235, 10**6) * h
        a, t = compare(mu, b)
        if d <= 5:
            ebits, tbits = (138, 19) if d <= 3 else ((136, 16) if d == 4 else (132, 12))
            assert a + e < F(1, 2**ebits) and t < F(1, 2**tbits)
            assert 23500000 + 10240 * d <= 24000000 and 10 * F(110, 100) ** d <= 235 * h
        print(
            "word losses, exhaustion and .0057 tail upper 2^-", d, expo(a + e), expo(t)
        )


def odd(paths):
    for path in paths:
        data = []
        for f in Path(path).glob("iid*/L5_n0_input.i8"):
            src = memoryview(f.read_bytes()).cast("b")[: 560 * 128]
            v = [sum(t * t for t in src[128 * i : 128 * (i + 1)]) for i in range(560)]
            data.append(
                max(
                    ceil(weight(j, sum(v[j:560:128])) * 10**12)
                    for j in range(1, 128, 2)
                )
            )
        assert len(data) == 48 and max(data) <= 10**7
        print("largest odd price in trillionths", path, max(data))


if __name__ == "__main__":
    assert __debug__
    check()
    recordings(sys.argv[1:])
    verify()
    odd(sys.argv[1:])
