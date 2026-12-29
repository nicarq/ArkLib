from fractions import Fraction as Q
from functools import cache
from math import comb, isqrt

assert __debug__
P = 10**18
MASS = 1 << 98
WEIGHTS = [1 if i % 4 == 0 else 2 for i in range(128)]
W = sum(WEIGHTS)
DIAGONAL = sum(w * w for w in WEIGHTS)
assert (W, DIAGONAL) == (224, 416)


def ceildiv(x, y):
    return -(-x // y)


def sqrtceil(x):
    return isqrt(x) + int(isqrt(x) ** 2 < x)


@cache
def cosine(k):
    k %= 512
    if k > 256:
        return cosine(512 - k)
    if k > 128:
        lo, hi = cosine(256 - k)
        return -hi, -lo
    if k == 0:
        return P, P
    if k == 128:
        return 0, 0
    lo, hi = cosine(2 * k)
    return isqrt(P * (P + lo) // 2), sqrtceil(ceildiv(P * (P + hi), 2))


def magnitude(pairs, n):
    lower = upper = 0
    for m, k in pairs:
        a, b = cosine(k)
        lower += m * (a if m >= 0 else b)
        upper += m * (b if m >= 0 else a)
    return ceildiv(max(-lower, upper), n)


@cache
def digit_transform(t):
    return min(P, magnitude(((1, 2 * t * (2 * j + 1)) for j in range(-8, 8)), 16))


def square(z):
    return (((z + 8) // 16 + 8) % 16 - 8) ** 2


def spectrum(power):
    values = [(43 - 2 * square(z)) ** power for z in range(256)]
    assert values == values[::-1]
    assert power == 2 or sum(values) == 0
    answer = [0] * 65
    for t in range(256):
        k = min(t % 128, (-t) % 128)
        answer[k] += magnitude(
            ((x, t * (2 * z + 1)) for z, x in enumerate(values)), 256 * 2**power
        )
    return answer


def cylinders():
    n, k, left = 128, 31, MASS
    while left:
        j = max(i for i in range(k, n + 1) if comb(i, k) <= left)
        c = comb(j, k)
        yield j, k, c
        n, k, left = j, k - 1, left - c


CYL = tuple(cylinders())
assert sum(c for n, k, c in CYL) == MASS


def norm(coeffs):
    def m(t):
        x = P
        for k in coeffs:
            x = ceildiv(x * digit_transform(t * k), P)
        return x

    fourth = ceildiv(3 * P + 4 * m(1) + m(2), 8)
    return sqrtceil(P * sqrtceil(P * fourth))


def bound(d, e):
    a = norm([d, e])
    b = norm([d, e, e])
    c = norm([d, d, e])
    v = max(norm([d, d, e, e]), norm([d + e, d - e]))
    total = max(32 * a + 96 * v, 32 * b + 32 * c + 64 * v)
    best = min(a, b, c, v)
    worst = max(a, b, c, v)
    acc = 0
    for n, k, mass in CYL:
        mean = min(worst, ceildiv(total - (128 - n) * best, n))
        acc += mass * mean**k * worst ** (31 - k)
    row = ceildiv(acc, MASS * P**30)
    return ceildiv(row**4, P**3)


def verify():
    a = spectrum(1)
    b = spectrum(2)
    pairs = 0
    for d, x in enumerate(a):
        for e, y in enumerate(a[: d + 1]):
            if x * y:
                pairs += x * y * bound(d, e) * (2 if e != d else 1)
    off = Q(pairs, P**3)
    diagonal = Q(sum(x * bound(d, 0) for d, x in enumerate(b)), P**2)
    moment = off + (diagonal - off) * Q(DIAGONAL, W**2)
    print(
        "off",
        ceildiv(off * 10**6, 1),
        "diagonal",
        ceildiv(diagonal * 10**6, 1),
        "moment",
        ceildiv(moment * 10**6, 1),
        "millionths",
    )
    assert off < Q(52317799, 10**6)
    assert diagonal < Q(437192199, 10**6)
    assert moment < Q(55508722, 10**6)
    for threshold in (3500, 3600, 3700, 3720, 3730):
        tail = moment / (Q(43, 2) - Q(threshold, 2 * W)) ** 2
        print(threshold, ceildiv(tail * 10**6, 1), "millionths")
        if threshold == 3700:
            assert tail < Q(316603, 10**6)
    return moment


if __name__ == "__main__":
    verify()
