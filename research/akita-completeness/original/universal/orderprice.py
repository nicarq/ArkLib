import json
import sys
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import comb
from pathlib import Path

assert __debug__

UNIT = 10**9
G = 1 << 256
B = 1 << 72
U = [
    int(row.split()[1])
    for row in (Path(__file__).resolve().parents[1] / "l3" / "fourier.txt")
    .read_text()
    .splitlines()
]
assert len(U) == 2863 and U[0] == 0 and U[-1] == 512 * UNIT
assert sorted(U) == U


def counts(n, stop):
    letters = Counter(i * i for i in range(-8, 8))
    denominator = Counter()
    multiplier = Counter()
    for i, a in letters.items():
        for j, b in letters.items():
            t = i + 2 * j
            denominator[t] += a * b
            multiplier[t] += a * b * (t + 32 * n * (i + 6 * j))
    assert denominator[0] == 1
    terms = [(t, denominator[t], multiplier[t]) for t in denominator if t]
    w = [1]
    for k in range(1, stop):
        value = sum((b - a * k) * w[k - t] for t, a, b in terms if t <= k)
        x, c = divmod(value, k)
        assert not c and x >= 0
        w.append(x)
    return w


def up(a, b):
    return -((-a) // b)


@cache
def tails(n):
    w = counts(n, 81000)
    divisor = 1 << (512 * n - 256)
    mass = G * divisor
    result = [G]
    for count in w:
        mass -= count
        assert mass >= 0
        result.append(up(mass, divisor))
    return result


@cache
def pivots(m, k):
    return [comb(i, k) for i in range(m + 1)]


def choice(q, m, s, c):
    a = [(m * B, m * B, 0, 0, 0)]
    for k in range(1, s + 1):
        scale = G**k
        num = comb(m, k) * q**k << c
        i = bisect_right(pivots(m, k), num // scale) - 1
        assert i >= k - 1
        if i >= m:
            continue
        slope = comb(i, k - 1)
        b = up((k - 1) * (i + 1) * B, k)
        h = up(num * B, scale * slope)
        a.append((b + h, b, h, k, i))
    return min(a)[1:]


@cache
def prices(n, m, s, h, c):
    a = tails(n)
    out = []
    for i in range(1, len(U)):
        du = U[i] - U[i - 1]
        if du:
            t = 50 * i - 49
            q = a[min(len(a) - 1, max(0, t - h))]
            b, x, k, r = choice(q, m, s, c)
            out.append((t, du, b, x, k, r))
    return out


def bill(d, s, h, c):
    b = x = 0
    for n, m in ((9, 432 // d), (10, 80 // d)):
        for _, du, a, z, *_ in prices(n, m, s, h, c):
            b += du * d * a
            x += du * d * z
    return Q(b, UNIT * B * 512), Q(x, UNIT * B * 512)


ROWS = (
    (1, 4, 1024, 140),
    (1, 5, 1024, 172),
    (1, 6, 1024, 204),
    (2, 4, 1024, 136),
    (2, 5, 1024, 166),
    (4, 5, 1024, 154),
    (8, 5, 1024, 137),
    (8, 6, 1024, 151),
    (1, 4, 448, 158),
    (4, 4, 448, 146),
    (8, 5, 448, 154),
)


def verify():
    for d, s, h, c in ROWS:
        b, x = bill(d, s, h, c)
        print(
            d,
            s,
            h,
            c,
            float(b),
            float(x),
            float((Q(39, 40) - b) * Q(992, 1000) / x),
            flush=True,
        )
        assert b + Q(1000, 992) * x < Q(39, 40)
        assert 80 % d == 0 and 432 % d == 0 and 1 <= s <= 80 // d


@cache
def grouped(d, s, h, c, n):
    m = (80 if n == 10 else 432) // d
    return [
        (t, Q(du, comb(i, k - 1)), k)
        for t, du, b, x, k, i in prices(n, m, s, h, c)
        if k
    ]


def replay(x, path):
    d = x[0]
    b, a = bill(*x)
    count = 0
    zero = 0
    maximum = Q(0)
    for line in path.open():
        _, e, *_ = json.loads(line)
        assert len(e) == 5904
        v = [sum(e[j:5712:512]) + 224 * (80 <= j < 272) for j in range(512)]
        direct = sum(U[min((y + 49) // 50, len(U) - 1)] for y in v)
        r = 0
        for n, start, stop in ((10, 0, 80), (9, 80, 512)):
            for j in range(d):
                y = sorted(v[start + j : stop : d])
                for t, f, k in grouped(*x, n):
                    if t > y[-k]:
                        continue
                    r += f * comb(len(y) - bisect_right(y, t - 1), k)
        count += 1
        zero += int(not r)
        r = Q(r, 512 * UNIT)
        assert Q(direct, 512 * UNIT) <= b + r
        maximum = max(maximum, r / a)
    print(x, count, zero, "largest charge / scaled ceiling", float(maximum))


if __name__ == "__main__":
    verify()
    if sys.argv[1:]:
        for case in ROWS:
            replay(case, Path(sys.argv[1]))
