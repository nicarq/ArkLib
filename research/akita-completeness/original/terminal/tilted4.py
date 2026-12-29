from math import comb, factorial, log, prod

from all4 import proj
from bias import herm
from classes4 import probability
from e4 import P, bigexp, cosine
from law import Q as q
from law import rec
from tail3 import upmom
from three import g

from terminal import F, Q, cache, ceil, density, explow, expup, mgf, mul, powup, product

assert __debug__
S, M, W = (14, 8), (10, 4), (4, 4)
rho = F(65, 1000)
eps = list(map(F, [".66", ".292", ".215", ".181", ".033"]))
X = 10**12


def up(x):
    return ceil(x * Q)


def clip():
    d = (F(1, 2), 1, 2, 4)
    aa = [F(expup(2 * rho * x), Q) for x in d]
    bias = [((a - 1) / (a + 1)) ** 2 for a in aa]
    assert prod((1 + x) / 2 for x in bias) ** 4 < F(1, 2**15)
    for h in range(1, 32):
        v = (h & -h).bit_length() - 1
        z = prod(
            1 - (1 - b) * (1 - F(cosine(int(4 * x * h))[1], P)) / 2
            for b, x in zip(bias, d)
        )
        assert z < eps[v] ** 2
        if v:
            assert z < eps[v - 1] ** 4


@cache
def masses(step, w):
    t = F(step * 1025 * w, 10**6 * 1024)
    a = [ceil(F(expup(t * i * i) * 10**19, Q)) for i in range(-16, 16)]
    assert 4 * (1 + F(1, 4) ** 20 * 10**19 / factorial(20)) < 8
    assert t * 256 < F(1, 4)
    coeff = [X]
    for h in range(1, 32):
        lo = sum(x * cosine(2 * h * i)[0] for i, x in enumerate(a, -16)) - 128 * P
        hi = sum(x * cosine(2 * h * i)[1] for i, x in enumerate(a, -16)) + 128 * P
        coeff.append(ceil(F(max(abs(lo), abs(hi)) * X, P * (sum(a) - 128))))
    return [
        (sum(coeff[:: 2 ** (e + 1)]), sum(coeff[2**e :: 2 ** (e + 1)]))
        for e in range(5)
    ]


def lists(M, r, h, don):
    rows = []
    for d in don:
        start = max(1, d[h - 1] // h - r)
        if r == 1 and h == 1:
            start = 31
        rows.append(
            [(comb(M, a), h * a) for a in range(start, M + 1) if (a - r) % 2 == 0]
        )
    return rows


@cache
def fee(step, n):
    don = (S, M) + (W,) * (n - 2)
    total = Q
    for e in range(4):
        p0, p1 = masses(step, 2)[e]
        q0, q1 = masses(step, 1)[e]
        assert p1 * q0 > q1 * p0
        tab = [powup(up(eps[e]), i) for i in range(n * 128 + 1)]
        for h in (1, 2):
            N = 128 // h
            for r in range(1, N + 1):
                a = []
                for l in range(max(0, r - 3 * N // 4), min(r, N // 4) + 1):
                    count = comb(N // 4, l) * comb(3 * N // 4, r - l)
                    v = (
                        p1 ** (h * (r - l))
                        * q1 ** (h * l)
                        * p0 ** (96 - h * (r - l))
                        * q0 ** (32 - h * l)
                    )
                    a.append((count, -(-v * Q // X**128)))
                rows = [a] + lists(N, r, h, don)
                while all(rows):
                    c = min(row[0][0] for row in rows)
                    charge = tab[sum(row[0][1] for row in rows[1:])]
                    total += c * mul(rows[0][0][1], charge)
                    for row in rows:
                        y, z = row[0]
                        if c == y:
                            row.pop(0)
                        else:
                            row[0] = (y - c, z)
    eta = F(max(masses(step, w)[4][1] for w in [1, 2]), X)
    return total + up((1 + eta) ** 128 - 1 - 128 * eta + eps[4] ** n * 128 * eta)


def ranks():
    err = 0
    for axis in range(-1, 9):
        for val in range(1 if axis == -1 else 2):
            for row in list(range(6, 12)) + ([-7, -8, -9, -10] if axis == -1 else []):
                start = 256 if row <= 6 else 0
                row = abs(row)
                N = 64
                if axis >= 6 and (start >> axis) & 1 != val:
                    if row == 6 and axis == 8:
                        start, N = 240, 16
                    else:
                        start ^= 1 << axis
                if row == 11 and start + N > 80:
                    continue
                assert start % N == 0
                late = [
                    j
                    for j in range(start, start + N)
                    if axis < 0 or (j >> axis) & 1 == val
                ]
                assert all(3312 <= 512 * row + j < 5712 for j in late)
                assert len(late) in (16, 32, 64)
                score = (q - 1) * F(q - 1, q - 2) ** 9 * rec((1,) * len(late), 1, 15)
                err += 32 * 2**16 * score / (1 if axis == -1 else q)
    print("endpoint log", -log(float(err)))
    assert err < F(1, 2**155)
    assert 2 * 4096 * 6 * comb(768, 24) * F(2, 16**146) < F(1, 2**395)
    assert 2 * 4096 * 6 * comb(768, 12) * F(2, 8**68) < F(1, 2**100)


def U(s, cut):
    start = 950000
    moments = [(m, upmom(m) + F(9 * 1500000**m, q)) for m in (22, 24)]

    def tail(x):
        return min(v / (x - 826000) ** m for m, v in moments)

    r = Q + mul(up(tail(start)), bigexp(s * (start - 705000)))
    h = 500
    for x in range(start, cut, h):
        r += product([up(tail(x)), bigexp(s * (x - 705000)), expup(s * h) - Q])
    print("log U", log(r) - log(Q))
    return r


def grid(x):
    return mul(powup(mgf(x, range(-16, 16)), 6), mgf(x, [0, 1, 1, 2]))


def full(x):
    return mul(powup(grid(x), 32), powup(grid(2 * x), 96))


def run(step, T, L, rate, cut, signed=False):
    a = F(9, 10)
    u = F(step, 10**6)
    s = a * u
    phi = s / 1024
    p = phi * (1 + F(1, 270))
    assert F(2) * p / a * 124 * 528 < rho
    rad = (rho - 2 * p / a * 124 * 528) ** 2 / (4 * p / a * 248)
    assert 2 * 307200 * 10**3 * Q < explow(rad)
    K = 1300
    assert 4 * F(31, 2) ** 2 + 224 * (F(1, 4) + 37**2 * proj(24)) <= K
    y = 2 * phi / (1 - a)
    B = F(31, 2) * 528 * 224
    j = (1 - a) * K * (F(bigexp(y * B), Q) - 1 - y * B) / B**2
    v = p * F(85, 4) / a
    D, Dt = (11350, 7600) if signed else (19220, 19220)
    td = p * (1 + v * Dt / (1 - 2 * v * D)) + j
    t = p / (1 - 2 * v * D) + j
    c = 1 / (1 - 2 * t * 961)
    assert 0 < t * c <= F(T, 10**9)
    assert 2 * v * D < 1 and c > 1
    fixed = (
        phi * 114688 * 135 / 2
        + 2 * phi
        + td * 619752000
        + t * c * (603000000 + F(192 * 12152, 4))
        + L
        - s * 25033103
    )
    f3 = fee(step, 3)
    f4 = fee(step, 4)
    assert f3 >= f4
    for k in (4, 6):
        for w in (1, 2):
            assert (
                density * g(2 * k * w * u, True) / g(k * w * u, False) ** 2
            ) ** 8 < 9
    inner = product(
        [
            up(F(1000, 999)),
            bigexp(F(".10")),
            powup(f3, 64),
            powup(f4, 448),
            powup(up(density), 6 * 128),
        ]
    )
    for w, n in [(1, 32), (2, 96)]:
        inner = mul(inner, powup(mgf(w * u * F(1025, 1024), range(-16, 16)), 512 * n))
    main = powup(full(4 * u), 3)
    add = product([powup(full(6 * u), 2), bigexp(2 * u * 344960)])
    herm(32, 6, ceil(s * 10**6), 705000, 950000, 36)
    extra = U(s, cut) + up(F(1, 100))
    assert 1800**20 * bigexp(20 * s * (1050000 - 705000)) * add**9 < q**20 * main**9 * Q
    outside = product(
        [
            40 * Q,
            powup(up(density), (300 + 96) * 128 + 1536),
            powup(full(s), 96),
            bigexp(s * 705000),
            extra,
        ]
    )
    for w, n in [(1, 32), (2, 96)]:
        outside = mul(outside, powup(mgf(w * s, [0, 1]), 192 * n))
    z = (
        F(Q, explow(-fixed)) ** 10
        * F(outside, Q) ** 10
        * F(inner, Q) ** 9
        * F(main, Q) ** 4
    )
    z2 = z * z * F(main, Q)
    high = F(21, 10) * F(upmom(44) + F(1500000**44, 2**210), (cut - 826000) ** 44)
    fail = 40 * (
        15 * F(probability(2), Q) ** 4
        + 20 * F(probability(5), Q) ** 3
        + F(18 * 6, q) * F(probability(2), Q)
    )
    err = (
        fail
        + high
        + F(1, 2**155)
        + F(1, 2**395)
        + F(18, q) * (F(1, 2**100) + F(1, 2**52))
        + F(4 * comb(9, 2), q * q)
    )
    if signed:
        err += F(Q, explow(97))
    print(
        step,
        T,
        L,
        "actual tilt",
        float(t * c * 10**9),
        "main",
        (log(z2.denominator) - log(z2.numerator)) / 20,
        "errors",
        -log(float(err)),
    )
    assert err < F(Q, bigexp(rate))
    assert z2 < (F(Q, bigexp(rate)) - err) ** 20


if __name__ == "__main__":
    clip()
    ranks()
    herm(32, 6, 89, 705000, 1050000, 52)
    run(100, 97, 17, 94, 1320000)
    run(110, 108, 23, 94, 1320000)
    run(100, 97, 19, 92, 1310000)
    run(110, 108, 25, 92, 1310000)
