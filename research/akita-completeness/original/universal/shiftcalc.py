import itertools
from collections import defaultdict
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from slotcollision import prices

assert __debug__
q = 2**32 - 99
scale = 2**52
m = 65536


def atan(a, n):
    return sum(F((-1) ** j, (2 * j + 1) * a ** (2 * j + 1)) for j in range(n))


num, den = 103993, 33102
assert F(num, den) < 16 * atan(5, 10) - 4 * atan(239, 9)


def cosine(j):
    x, y = (2 * j * num) ** 2, (m * den) ** 2
    a, b = 1, 1
    for k in range(10, 0, -1):
        b *= y * (2 * k) * (2 * k - 1)
        a = b - a * x
    return 1 + a * scale // b


cos = [cosine(j) for j in range(m // 2 + 1)]
cos += cos[-2:0:-1]


def ceiling(a, b):
    return (a + b - 1) // b


def correlation(width, pairs):
    coeff = defaultdict(F)
    for v in pairs:
        for i in v:
            for j in v:
                coeff[i - j] += F(1, width * len(v))
    return [coeff[i] for i in range(-width + 1, width)]


def high_corr():
    groups = defaultdict(list)
    for a in range(-92, 165):
        for b in range(-92, 165):
            groups[(b - a, b % 8 - a % 8, b // 8 % 8 - a // 8 % 8)].append(a)
    by = defaultdict(list)
    for k, v in groups.items():
        by[k[0]].append(v)
    return {d: correlation(257, v) for d, v in by.items()}


def square(data, denom):
    n = len(data[0])
    v = 0
    assert 2 * n * (4 * scale) ** 2 < 2**144
    for a in data:
        c = [int(t * scale) for t in a]
        assert sum(c) <= 4 * scale
        v += (
            int.from_bytes(b"".join(x.to_bytes(18, "little") for x in c), "little") ** 2
        )
    p = v.to_bytes(18 * (2 * n - 1), "little")
    f = [int.from_bytes(p[i : i + 18], "little") for i in range(0, len(p), 18)]
    return f[n - 1 :], denom * scale**2, denom * scale**2 - sum(f)


def root(coeff, den, error):
    curve = 2 * sum((7 * j) ** 2 * a for j, a in enumerate(coeff))
    pad = ceiling(curve, 8 * m * m) + error
    values = [
        coeff[0] * scale
        + 2 * sum(a * cos[i * j % m] for j, a in enumerate(coeff[1:], 1))
        for i in range(m // 2 + 1)
    ]
    vals = [
        1 + isqrt((max(x, y) + scale * pad) * scale // den)
        for x, y in itertools.pairwise(values)
    ]
    return vals + vals[::-1]


def estimate(data, den):
    c, d, _ = square(data, den)
    loss = ceiling(sum(len(x) * 8 for x in data) * scale, 1)
    return root(c, d, loss)


def pack(v):
    return [ceiling(max(x, y), scale // 2**20) for x, y in zip(v, v[1:] + v[:1])]


def low():
    v = estimate([correlation(8, [range(j), range(j, 8)]) for j in range(8)], 8)
    t = []
    for i in range(2**18):
        x = v[i >> 2]
        for b in (2, 16, 128):
            j = i * b % m
            x = ceiling(x * max(v[j : j + b]), scale)
        t.append(x)
    return pack(t)


def high():
    v = high_corr()
    buckets = [range(-256, -254), range(-256, 2), range(257), range(255, 257)]
    by = [estimate([v[i] for i in group], 256 * 256**2) for group in buckets]
    return pack([ceiling(sum(x) * 257, 1) for x in zip(*by)])


def replay():
    a, b = low(), high()
    print(max(a), max(b), sum(a) / 2**38, sum(b) / 2**36, flush=True)
    assert max(a + b) <= 2**21
    with TemporaryDirectory() as tmp:
        runner = str(Path(tmp) / "shiftcalc")
        run(
            [
                "c++",
                "-O3",
                "-std=c++17",
                str(Path(__file__).with_name("shiftcalc.cpp")),
                "-o",
                runner,
            ],
            check=True,
        )
        run([runner], input="\n".join(map(str, a + b)), text=True, check=True)


replay()

eta = F(2**32, q)
e = F(257 * 2**24 - q, q)
assert 2**24 * 257 < 2 * q
assert 99**2 < 256 * 39
assert (F(1) + 3 * e) ** 2 * eta**3 / 500 < 4 * F(23, 1000) ** 2
offset = 4 * (8**10 - 1) // 7
assert (-(2**31) + offset) // 8**8 == -92
assert (2**31 - 1 + offset) // 8**8 == 164
assert 8**8 == 2**24
assert 99 * 2 < 8**8
assert 2**63 + 63 < 2**64 and 2**114 + 2**108 < 2**128
collision = F(0)
for j in range(11):
    groups = [divmod(8 * j + k, 11) for k in range(8)]
    cost = F(1)
    for g in {i for i, k in groups}:
        low_words = [k for i, k in groups if i == g and k < 10]
        n = len(low_words)
        if n < 2:
            continue
        gap = 9 - max(low_words)
        shift = F(5, 4) if gap == 0 else 1 + F(1, 2 * 8**gap)
        p = prices[min(n, 6)] * prices[max(0, n - 6)] * shift
        cost *= min(1, (1 + 3 * e) * (p * eta**2 + (1 + e) ** 2 - 1) + F(23, 1000))
    print(j, float(cost))
    collision += cost**256
assert collision < F(1, 2**374)
