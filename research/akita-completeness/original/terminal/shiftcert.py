from collections import Counter

from dualcert import adj, rate, rise
from tilted4 import F, Q, bigexp, ceil, clip, density, explow, herm, log, ranks

assert __debug__


def proof(lam, whole):
    D, V, Frob, f, k, d, c, l = (
        1715,
        4096,
        64,
        F("5.1"),
        F(".00130"),
        F("1.89"),
        F(".0105"),
        F("5.1"),
    )
    if whole:
        D, V, Frob, f, k, d, c, l = (
            1463,
            2209,
            47,
            F("4.5"),
            F(".00123"),
            F("1.35"),
            F(".0102"),
            F("4.5"),
        )
        trace = F(224 * (2128 * 56 + 192 * 224), 10**6)
        assert trace < 37 and (2 * 81 - 37) ** 2 >= 37 * (37 + 256 * F(3, 2))
        assert (1488 - 81) ** 2 >= 7 * 128 * V
        packed = [1] * 16 + [2] * 48 + [1] * 16
        radius = sum(
            F(x, 2) * (1 - (F(22, 7) * F(2 * i - 79, 256)) ** 2 / 2)
            for i, x in enumerate(packed)
        )
        assert radius > 0 and 2 * 4 * 512 * F(7, 4) * radius**2 > 22 * 10**6
        assert (2 * 47 - 15) ** 2 >= 15 * (15 + 254 * F(3, 2))
        assert D > 56 and (D - 56) ** 2 >= 7 * 128 * V
    assert V == Frob**2 and l == f
    assert d * d >= F(2, 3) * k * V
    assert c * c >= k / 12
    loss = F(1, 16)
    assert loss == F(1, 16)
    T = F(".13")
    beta = F(".243")
    opt = []
    prev_t, prev_R = F(0), F(-4)
    for step in range(40, 121, 10):
        t, L = rate(step, whole)
        assert prev_t < t < T
        assert t * (324 + (L - prev_R) / (t - prev_t)) <= 130
        prev_t, prev_R = t, L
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
                - 324 * t
                + heat
            )
            fourth = k * B * B + 12 * t * B * d + 12 * t * t * V
            for z in range(18, 31):
                a = F(z, 100)
                p = a / (1 + a)
                lo = max(0, p * (1 - (c * B + 6 * t * l) / 40))
                hi = 1 / (4 * (1 - a * a)) + F(2, 1230)
                bw = (lo + hi) / 2
                ch = ((hi - lo) ** 2 / 4 + loss * bw * bw) * B * t * f / (1 - w)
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
    allowance = 6 if whole == 1 else 5 if whole == 2 else 2
    assert total * F(bigexp(F(allowance)), Q) + F(
        Q, explow(94 if whole == 2 else 96)
    ) < F(Q, bigexp(92))
    assert 40 * density ** ((300 + 96) * 128 + 768) < 41


if __name__ == "__main__":
    clip()
    ranks()
    herm(32, 6, 89, 705000, 1050000, 52)
    proof(F("24.3"), False)
    proof(F("24"), True)
    proof(F("24"), 2)
