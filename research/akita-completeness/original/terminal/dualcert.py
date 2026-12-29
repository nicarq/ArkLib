from collections import Counter

from free4 import cost
from tilted4 import (
    F,
    M,
    Q,
    S,
    U,
    W,
    bigexp,
    cache,
    ceil,
    clip,
    comb,
    density,
    explow,
    full,
    g,
    herm,
    log,
    mgf,
    powup,
    probability,
    product,
    proj,
    q,
    ranks,
    rho,
    up,
    upmom,
)

assert __debug__


@cache
def rate(step, whole):
    a = F(9, 10)
    u = F(step, 10**6)
    s = a * u
    phi = s / 1024
    p = phi * (1 + F(1, 270))
    assert 2 * p / a * 124 * 528 < rho
    rad = (rho - 2 * p / a * 124 * 528) ** 2 / (4 * p / a * 248)
    assert 2 * 307200 * 10**3 * Q < explow(rad)
    K = 1300
    assert 4 * F(31, 2) ** 2 + 224 * (F(1, 4) + 37**2 * proj(24)) <= K
    y = 2 * phi / (1 - a)
    B = F(31, 2) * 528 * 224
    j = (1 - a) * K * (F(bigexp(y * B), Q) - 1 - y * B) / B**2
    v = p * F(85, 4) / a
    D = 11350
    Dt = 7600
    td = p * (1 + v * Dt / (1 - 2 * v * D)) + j
    t = p / (1 - 2 * v * D) + j
    assert 2 * v * D < 1
    if step == 96:
        assert F(894, 10**10) < t < F(8941, 10**11)
    if whole:
        fixed = (
            phi * 114688 * 135 / 2
            + 2 * phi
            + td * 2400 * 12152 * F(85, 4)
            + t * 603000000
            + s * (705000 + 41664 - 25033103)
        )
        for k in (4, 6):
            for w in (1, 2):
                assert (
                    density * g(2 * k * w * u, True) / g(k * w * u, False) ** 2
                ) ** 8 < 9
        f3 = cost(step, (S, M, W))
        f4 = cost(step, (S, M, W, W))
        assert f3 >= f4
        inner = [
            bigexp(F(".10")),
            up(F(1000, 999)),
            powup(up(density), 6 * 128),
            powup(f3, 64),
            powup(f4, 448),
        ]
        for w, n in [(1, 32), (2, 96)]:
            inner.append(powup(mgf(w * u * F(1025, 1024), range(-16, 16)), 512 * n))
        main = powup(full(4 * u), 3)
        add = product([powup(full(6 * u), 2), bigexp(2 * u * 344960)])
        assert 1800**20 * add**9 < q**20 * main**9
        outside = product(
            [
                40 * Q,
                powup(up(density), (300 + 96) * 128 + 768),
                powup(full(s), 96),
                up(F(101, 100)),
            ]
        )
        z = (
            F(Q, explow(-fixed)) ** 20
            * F(outside, Q) ** 20
            * F(product(inner), Q) ** 18
            * F(main, Q) ** 9
        )
        err = (
            40
            * (
                15 * F(probability(2), Q) ** 4
                + 20 * F(probability(5), Q) ** 3
                + F(18 * 6, q) * F(probability(2), Q)
            )
            + F(1, 2**155)
            + F(4 * comb(9, 2), q * q)
            + F(Q, explow(97))
        )
    else:
        fixed = (
            phi * 114688 * 135 / 2
            + 2 * phi
            + td * 2048 * 12152 * F(85, 4)
            + t * 603000000
            + s * (935496 + 41664 - 25033103)
        )
        for w in (1, 2):
            assert (density * g(8 * w * u, True) / g(4 * w * u, False) ** 2) ** 8 < 9
        inner = [
            bigexp(F(".10")),
            up(F(1000, 999)),
            full(4 * u),
            powup(up(density), 4 * 128),
        ]
        for w, n in [(1, 32), (2, 96)]:
            inner.append(powup(mgf(w * u * F(1025, 1024), range(-16, 16)), 512 * n))
        inner.append(powup(cost(step, (S, M, W, W)), 448))
        for rem in [(M, W, W), (S, W, W), (S, M, W), (S, M, W)]:
            inner.append(powup(cost(step, rem), 16))
        outside = product(
            [40 * Q, powup(up(density), (300 + 96) * 128 + 768), powup(full(s), 96)]
        )
        z = F(Q, explow(-fixed)) ** 10 * F(outside, Q) ** 10 * F(product(inner), Q) ** 9
        err = (
            40 * (F(probability(2), Q) ** 4 + 4 * F(probability(5), Q) ** 3)
            + F(1, 2**155)
            + F(4 * comb(9, 2), q * q)
            + F(Q, explow(97))
        )

        z = z * z
    if whole == 2:
        cut = 1310000
        herm(32, 6, ceil(s * 10**6), 705000, 950000, 36)
        assert (
            1800**20 * bigexp(20 * s * (1050000 - 705000)) * add**9
            < q**20 * main**9 * Q
        )
        z *= F(U(s, cut) + up(F(1, 100)), up(F(101, 100))) ** 20
        err += (
            F(21, 10) * F(upmom(44) + F(1500000**44, 2**210), (cut - 826000) ** 44)
            + F(1, 2**395)
            + F(18, q) * (F(1, 2**100) + F(1, 2**52))
        )
    rate = F(int(1000 * (log(z.denominator) - log(z.numerator)) / 20) - 1, 1000)
    assert z * bigexp(20 * rate) < Q
    assert err * bigexp(94 if whole == 2 else 96) < Q
    return t * 10**6, rate


@cache
def adj(a):
    w = 126 * a / (1 + a) ** 2
    term = F(1)
    val = term
    for i in range(1, 80):
        term *= w * w / (4 * i * i)
        val += term
    assert w * w < 2 * 80 * 80
    f = (val + term) * Q / explow(w)
    v = f * a ** (-31) * (1 + a) ** 126 * (1 + 126 * a / (123 * (1 + a) ** 3)) / 2**98
    z = F(ceil(10**5 * log(float(v))) + 1, 10**5)
    assert v * Q <= explow(z)
    return 12 * z


def rise(x):
    assert 0 <= x < 1
    return sum(x**i / i for i in range(2, 31)) + x**31 / (31 * (1 - x))


def proof(lam, whole):
    D, V, Frob, f, k, d, c, l = (
        2865,
        8850,
        95,
        F("6"),
        F(".00121"),
        F("1.83"),
        F(".003"),
        F("4.3"),
    )
    if whole:
        D, V, Frob, f, k, d, c, l = (
            2490,
            7000,
            85,
            F("6"),
            F(".00116"),
            F("1.43"),
            F(".0024"),
            F("3"),
        )
    T = F(".13")
    beta = F(".243")
    opt = []
    for step in range(40, 121, 10):
        t, L = rate(step, whole)
        assert 0 < t < T
        t = F(ceil(t * 10**6), 10**6)
        L -= F(603, 10**6)
        w = 2 * t * F(".283") * f
        heat = F(ceil(10**6 * rise(w) / 2 * (Frob / f) ** 2), 10**6)
        fac = 1 / (1 + 2 * beta * lam * (T - t))
        opt.append((t, L, w, heat, fac))
    total = 0
    radii = Counter(
        2 * (i * i + j * j)
        for i in range(-14, 15)
        for j in range(-14, 15)
        if 2 * (i * i + j * j) <= 370
    )
    for r, count in radii.items():
        best = 100
        for t, L, w, heat, fac in opt:
            B = 4 * T * lam * r * fac**2
            raw = (
                r * (-1 + 4 * beta**2 * lam**2 * (T - t) * T * fac**2)
                - L
                - 603 * t
                + heat
            )
            fourth = k * B * B + 12 * t * B * d + 12 * t * t * V
            for z in range(18, 31):
                a = F(z, 100)
                p = a / (1 + a)
                lo = max(0, p * (1 - (c * B + 6 * t * l) / 40))
                hi = 1 / (4 * (1 - a * a)) + F(2, 1230)
                bw = (lo + hi) / 2
                ch = ((hi - lo) ** 2 / 4 + F(".0315") * bw * bw) * B * t * f / (1 - w)
                value = (
                    adj(a)
                    + (p / 2 + F(1, 1230)) * (B + 2 * t * D)
                    + p * (1 - 3 * p) * fourth / 24
                    + raw
                    + ch
                )
                best = min(best, value)
        q = F(ceil(1000 * best), 1000)
        assert q < 0
        total += F(count * Q, explow(-q))
    rate0 = 1 / (1 + 2 * F(".2625") * T * lam)
    assert rate0 > F(".34")
    tail = 41 * F(Q, explow(F(".30") * 370)) * 64
    total = (total + tail) * F(200, 314) * F(bigexp(F(".031")), Q)
    print("log", log(float(total)), flush=True)
    allowance = 4 if whole == 1 else 3 if whole == 2 else 1
    assert total * F(bigexp(F(allowance)), Q) + F(
        Q, explow(94 if whole == 2 else 96)
    ) < F(Q, bigexp(92))
    assert 40 * density ** ((300 + 96) * 128 + 768) < 41


if __name__ == "__main__":
    clip()
    ranks()
    herm(32, 6, 89, 705000, 1050000, 52)
    proof(F("24.9"), False)
    proof(F("25"), True)
    proof(F("25"), 2)
