from math import comb, isqrt, log

from terminal import (
    F,
    Q,
    cache,
    ceil,
    density,
    explow,
    expup,
    factorial,
    mgf,
    mul,
    powup,
    product,
)

P = 10**12


@cache
def cosine(i):
    i %= 64
    if i == 0:
        return P, P
    if i == 16:
        return 0, 0
    if i > 32:
        return cosine(64 - i)
    if i > 16:
        l, h = cosine(32 - i)
        return -h, -l
    l, h = cosine(2 * i)
    return isqrt(P * (P + l) // 2), isqrt(P * (P + h) // 2) + 1


def fourier(t):
    X = 10**19
    assert 0 < t and t * 256 < F(1, 4)
    v = [-(-expup(t * x * x) * X // Q) for x in range(-16, 16)]
    assert 4 * F(1, 4) ** 20 / factorial(20) < F(1, X)
    q = [F(1)]
    for h in range(1, 32):
        a = b = 0
        for x, w in zip(range(-16, 16), v):
            l, r = cosine(2 * x * h)
            a += l * w - 2 * P
            b += r * w + 2 * P
        q.append(F(ceil(F(max(abs(a), abs(b)), sum(v) - 128)), P))
    return tuple(
        F(ceil(P * y), P)
        for y in [
            sum(q[0::2]),
            sum(q[1::2]),
            max(q[j] + q[j + 16] for j in range(0, 16, 2)),
            max(q[j] + q[j + 16] for j in range(1, 16, 2)),
        ]
    )


def fixedpow(a):
    return [powup(ceil(a * Q), n) for n in range(129)]


@cache
def constants(t, d):
    p0, p1, a0, a1 = fourier(2 * t)
    q0, q1, b0, b1 = fourier(t)
    assert q0 <= p0 and b0 <= a0 and 2 * q1 <= p1 and 2 * b1 <= a1
    assert a1 * p0 <= a0 * p1
    e = F(638, 1000)
    x = F(314, 3200)
    assert 16 * e * (x - x**3 / 6) > 1
    ep = fixedpow(e)
    p0s, p1s, a0s, a1s = map(fixedpow, [p0, p1, a0, a1])
    vals = [0] * 4
    eta = F(1, 3000)
    assert a0 <= 1 + eta
    base = ceil(Q * ((1 + eta) ** 48 - 48 * eta + 48 * eta**2))
    for r in range(1, 129):
        rh = 0
        m = 0
        for a in range(max(1, d - r), 129):
            while (
                m < min(a, r)
                and sum((d + (1 << i) - 1) >> i for i in range(m + 1)) <= a + r
            ):
                m += 1
            assert 1 <= m <= r
            k = r - m
            if k > 128 - a:
                continue
            f = product([a1s[k], p1s[r - k], a0s[128 - a - k], p0s[a + k - r], ep[a]])
            rh = max(rh, f)
        mass = sum(
            F(comb(32, j) * comb(96, r - j), 2**j) for j in range(min(32, r) + 1)
        )
        for n in range(1, 4):
            vals[n] += ceil(mass * mul(rh, powup(ep[max(1, d - r)], n - 1)))
    print("s,d,excess", float(t), d, *[round(v / Q, 8) for v in vals])
    return tuple(v + base for v in vals)


def bigexp(x):
    assert isinstance(x, (int, F))
    x = F(x)
    n = 1 << ceil(x).bit_length()
    return powup(expup(x / n), n)


def lexp(x):
    return log(x) - log(Q)


def coshroot(h):
    assert 0 <= h <= 30 * Q
    u = Q
    v = Q
    for i in range(1, 27):
        den = Q * (2 * i) * (2 * i - 1)
        u = (u * h + den - 1) // den
        v += u
    return v + u


@cache
def radial(t, L, U, jmax, q=(31, 53, 68, 80, 90, 96, 99, 100), step=4):
    N = 372
    c = 1 - 2 * t * (U + jmax)
    assert 0 < c < 1
    lam = F(83, 100)
    d = 1 - 4 * t * t * U * L * lam**2
    groups = []
    prev = 0
    for i, (lo, hi) in enumerate(zip((0,) + q, q)):
        n = (i + 1) * N // 8 - i * N // 8
        mass = F(hi - lo, 100)
        if i:
            assert mass / n <= prev
        prev = mass / n
        r = ceil(n * c)
        a = 4 * t * L * (1 - 2 * t * U * lam) ** 2 * mass / (r * c)
        groups.append((r, ceil(Q * a)))
    count = 500 * step
    assert d > F(4, 5)
    assert sum(F(r * (isqrt(h * Q // 500) + 1), 2 * Q) for r, h in groups) <= d - F(
        1, 5
    )
    scale = bigexp(d / step)
    total = 0
    for i in range(1, count + 1):
        f = product([powup(coshroot((h * i + step - 1) // step), r) for r, h in groups])
        total += f
        if i != count:
            total = mul(total, scale)
    lower = explow(d * (500 - F(1, step)))
    return ceil(F(Q, lower) * (F(total, step) + 5 * f))


def check(
    st=94,
    D=10700,
    Dt=5500,
    d=14,
    g=9,
    L=5700000,
    V=615000000,
    U=700000,
    jmax=53000,
    Frob=3500000,
    lo=10400000,
    fee="2.84",
    price=4096,
    suffix=True,
):
    s = F(st, 10**6)
    u = F(1, 5000)
    a = s / u
    g = F(g, 100)
    b = 1 - a - g
    assert b > 0
    phi = s / 1024
    h = F(135)
    strength = phi * (1 + 1 / (2 * h))
    trace = 2400 * 12152 * F(85, 4)
    assert trace == 619752000
    roll = F(31, 2) * 528 * 224
    y = 2 * phi / g
    e = F(638, 1000)
    assert sum(F(P, 2 * cosine(16 - min(i, 32 - i))[0]) for i in range(1, 32)) < 37
    assert 37 * 3 * 114688 * 5952 * e**93 < 1
    assert 2 * (F(31, 2)) ** 2 + 224 * (F(1, 4) + 6 * 37**2 * e ** (2 * (d - 2))) <= 600
    j = g * 600 * (F(bigexp(y * roll), Q) - 1 - y * roll) / roll**2
    v = strength * F(85, 4) / b
    assert 2 * v * D < 1
    td = strength * (1 + v * Dt / (1 - 2 * v * D)) + j
    t = strength / (1 - 2 * v * D) + j
    fixed = (
        phi * 114688 * h / 2
        + 2 * phi
        + td * trace
        + t * (V - lo)
        + t * t * Frob**2 / (1 - 2 * t * (U + jmax))
    )
    low = u * F(1025, 1024)
    cc = constants(low, d)
    inside = product(
        [
            powup(cc[2], 64),
            powup(cc[3], 448),
            bigexp(F(fee)),
            powup(ceil(Q * density), 12 * 128),
        ]
    )
    outside = product(
        [
            price * Q,
            powup(ceil(Q * density), (300 + 96) * 128 + 768 + (768 if suffix else 0)),
        ]
    )
    if not suffix:
        fixed += 41664 * s
    for w, n in [(1, 32), (2, 96)]:

        def grid(x):
            return mul(powup(mgf(x, range(-16, 16)), 6), mgf(x, [0, 1, 1, 2]))

        inside = product(
            [
                inside,
                powup(grid(w * u), 12 * n),
                powup(mgf(w * low, range(-16, 16)), 512 * n),
            ]
        )
        outside = mul(outside, powup(grid(w * s), 96 * n))
        if suffix:
            outside = mul(outside, powup(mgf(w * s, [0, 1]), 192 * n))
    r = radial(t, L, U, jmax)
    outside = mul(outside, r)
    bound = ceil(lexp(inside) * 10**6)
    assert inside < explow(F(bound, 10**6))
    margin = s * 25033103 - fixed - a * F(bound, 10**6) - 96
    sl = float(margin) - lexp(outside)
    print("D,L,s", D, L, st, "radial", round(lexp(r), 6), "slack", round(sl, 6))
    return margin, outside


def certify(margin, **kwargs):
    delta, lhs = check(**kwargs)
    assert lhs < explow(delta - F(margin))


if __name__ == "__main__":
    assert __debug__
    certify(".90", D=11000)
    certify(
        "1.2",
        st=91,
        D=11000,
        L=6000000,
        V=616000000,
        U=800000,
        jmax=55000,
        Frob=3600000,
        lo=9500000,
        price=40,
    )
    certify(
        ".50",
        st=91,
        D=11000,
        L=5900000,
        V=616000000,
        U=800000,
        jmax=55000,
        Frob=3600000,
        lo=9500000,
        price=40,
        suffix=False,
    )
    assert explow(96) > Q * 2**138
