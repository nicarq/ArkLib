from functools import cache
from math import ceil, exp, factorial, isqrt, log

from rawlinear import B, F, P, cos_range, ex, logup, m2, op, root, sin_range

assert __debug__
sizes = (12, 2, 7, 3)
parts = tuple(map(F, (".46", ".82", ".65", ".79")))
cuts = (8, 16, 32, 48, 64, 96, 128, 160)
scale = 10**480
omitted = frozenset(range(129, 141)) | {151, 152} | (set(range(184, 195)) - {191})


def constants():
    trace = mu = error = raw = largest = F(0)
    for j in range(12):
        cells = range(64 * j, 64 * (j + 1))
        s = parts[j - 6] if 6 <= j <= 9 else F(1)
        lost = sizes[j - 6] if 6 <= j <= 9 else 0
        clean = {i // 3 for i in cells if i // 3 not in omitted}
        assert sum(i // 3 in omitted for i in cells) == 3 * lost
        high = sum(i % 3 == 2 for i in cells)
        low, b, h = [
            sum(i % 3 == k and i // 3 in clean for i in cells) for k in range(3)
        ]
        assert high == h + lost
        assert sum(3 * c + 2 in cells and 3 * c + 1 not in cells for c in clean) <= 1
        mu += m2 * ((low + b - F(17 * h, 256)) / 64) ** 2 / s
        bias = F(".0001") * (low + F(h, 256)) + F(".827") * (b - F(h, 16) + F(1, 8))
        error += F(".291") * (bias / 64) ** 2 / s
        raw += high**2 / s
        count = (len(clean) + F(lost, 103)) / s
        trace += count
        largest = max(largest, count)
    raw *= F(".2625") * 2048 * 1067 * F("1.697") / (1024 * 256) ** 2
    trace *= 62 * 103 * 224 * B / 64**2
    largest *= 62 * 103 * 128 * B / 64**2
    assert mu <= F(".33272") and error <= F(".21798")
    assert raw <= F(".09146") and trace <= F(".16567") and largest <= F(".008571")


def tariff(N, k, low):
    x = ex(-F(".00149") * N * k)
    y = ex(-F(".00149") * N * low)
    v = min(F(1), max(x, root((1 + y) / 2)))
    assert v <= 1

    def bound(z):
        return (
            (128 * 43 - 1536) * log(1 + 4 * z * float(x) + 2 * z * z * (1 + float(y)))
            + 3072 * log(1 + 2 * z)
            - 86 * (129 * log(2) + 31 * log(z))
        ) / (2 * N)

    a = (31 * 43 * log(float(v)) + 1536 * log(1 + 0.246 * (1 / float(v) - 1))) / N
    z = F(min(range(150, 341, 2), key=lambda j: bound(j / 1000)), 1000)
    b = bound(float(z))
    fee = F(ceil(exp(min(0, a, b)) * 10**8) + 1, 10**8)
    if a <= b:
        assert v ** (31 * 43 - 1536) * (F(".754") * v + F(".246")) ** 1536 <= fee**N
    else:
        u = 1 + 4 * z * x + 2 * z * z * (1 + y)
        assert u ** (128 * 43 - 1536) * (1 + 2 * z) ** 3072 <= (
            2**129 * z**31
        ) ** 86 * fee ** (2 * N)
    return fee


@cache
def charges(N):
    data = {}
    out = [1]
    for h in range(1, 129):
        key = (min(120, h * h), min(120, 4 * min(h, 128 - h) ** 2))
        if key not in data:
            data[key] = tariff(N, *key)
        out.append(data[key])
    return out


@cache
def spectra():
    z = [
        255 * (2 * ((i + 8) % 16) - 15) + 240 * (2 * (((i + 8) // 16 + 8) % 16) - 15)
        for i in range(256)
    ]

    def coeff(trig, h):
        return [trig(4 * h * j) for j in range(256)]

    tables = [(coeff(cos_range, h), coeff(sin_range, h)) for h in range(129)]
    out = []
    v = [1] * 256
    for _ in range(max(cuts)):
        v = [x * y for x, y in zip(v, z, strict=True)]

        def bound(t, v=v):
            lo = sum((a if y >= 0 else b) * y for (a, b), y in zip(t, v, strict=True))
            hi = sum((b if y >= 0 else a) * y for (a, b), y in zip(t, v, strict=True))
            return max(abs(lo), abs(hi))

        out.append(
            [
                (1 if h in (0, 128) else 2) * (isqrt(bound(c) ** 2 + bound(s) ** 2) + 1)
                for h, (c, s) in enumerate(tables)
            ]
        )
    return out


def rounded(x):
    return ceil(scale * x)


def prod(u, v):
    return [
        -(-sum(u[i] * v[j - i] for i in range(j + 1)) // scale) for j in range(len(u))
    ]


def power(t, k):
    if k == 1:
        return t
    h = power(t, k // 2)
    p = prod(h, h)
    return prod(p, t) if k % 2 else p


def coefficients(N):
    fee = charges(N)
    values = [1]
    for i, row in enumerate(spectra()[:N], 1):
        total = sum(x * y for x, y in zip(row, fee, strict=True))
        values.append(F(total, 256 * P * 512**i * factorial(i)))
    u = [rounded(F(".152") ** i / (12**i * factorial(i))) for i in range(N + 1)]
    for w, n in ((1, 4), (2, 12)):
        d = root(16 * w * B) / 8
        u = prod(u, power([rounded(x * d**i) for i, x in enumerate(values)], n))
    out = [scale] + [0] * (N // 2)
    for k, s in zip(sizes, parts, strict=True):
        p = power(u, k)
        v = [
            ceil(p[2 * i] * factorial(2 * i) / ((1 - s) ** i * factorial(i)))
            for i in range(N // 2 + 1)
        ]
        out = prod(out, v)
    return out


@cache
def cap():
    assert root(F(".291")) * 12 * 4 * 31 / (64 * 256) < F(".05")
    assert root(m2) * F(24, 64) < F(".102")
    assert root(224 * op) * 16 * 12 / 64 <= F("1.74")
    return sum(
        (F("1.79") * k / 12) ** 2 / (1 - s) for k, s in zip(sizes, parts, strict=True)
    )


@cache
def polynomial():
    out = []
    for n in cuts:
        c = coefficients(n)
        out.extend(c[len(out) :])
    return out


@cache
def price(t):
    assert 0 <= t <= 19
    c = polynomial()
    b = cap()
    k = len(c) - 1
    p = F(c[-1] * factorial(k), scale) * ex(t * b / 256) ** 256 / b**k
    x = sum(F(a, scale) * t**j for j, a in enumerate(c[:-1]))
    return logup(x + p)


if __name__ == "__main__":
    constants()
    for i in range(20):
        print(i, float(price(F(i))), flush=True)
