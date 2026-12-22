from multiplier import envelope, known
from tariffs import (
    BLOCKS,
    F,
    Q,
    ceil,
    coeff,
    d,
    density,
    dotpoly,
    ensemble,
    eps,
    eta,
    ev,
    h,
    mag,
    polypowers,
    wts,
)

S = F(3, 40)
W36 = F(20567920217 + 32574022025, 46095619198) - 1
sigma36 = F(27, 200) * W36
sigma22 = tuple(F(k, 10**6) for k in (981, 509, 491, 475))
triples = (
    (5, F(1, 14), 3, 15),
    (F(21, 4), F(1, 25), F(11, 5), F(103, 10)),
    (F(11, 2), F(3, 250), F(31, 20), F(19, 2)),
    (6, 0, 1, 8),
    (7, 0, 1, F(45, 8)),
    (9, 0, 1, 5),
)


def occupied(v):
    ans = 0
    for b in BLOCKS:
        n = 2 if b in (0, 3) else 3
        bands = [
            sum((3312 + 80 * b + 8 * r) % 512 >= k for k in (80, 240, 272))
            for r in range(10)
        ]
        ans += sum(sorted((v[i] for i in bands), reverse=True)[:n])
    return ans


def windows():
    exact, m = ensemble(F(41, 10))
    assert W36 > 0
    total = paired = 0
    for w, bands in wts:
        for i in bands:
            a = coeff(i)[0]
            u = list(polypowers(a, 2))
            r = h / (w * 1000)
            s = F(27, 200)
            assert r**2 * dotpoly(exact, u[2]) <= s**2
            assert dotpoly(exact, u[1]) <= 0
            mag0 = 8 * r * abs(ev(a, F(-4816, 400)))
            zero = mag0 * 2200**6
            total = max(total, 15 * S / s * (r * mag(a) + 2 * s) ** 2 + 9 * zero)
            paired = max(
                paired,
                2
                * 15
                * S
                * (4 * r * dotpoly(m, u[1], True) + r**2 / s * dotpoly(m, u[2], True)),
            )
    assert paired <= 48 and 10 * d * W36 * total < 2**73
    assert F(24, 10**9) * 2**100 > 2**73
    zref = (
        9
        * 8
        * h
        / 1000
        * max(abs(ev(coeff(i)[0], F(-4816, 400))) for i in range(4))
        * F(1, 16**6)
        * 36
        * d
        * density
    )
    print(
        "windows full mass < 2^73 weighted, paired millionths",
        ceil(paired * 10**6),
        "zero reference ppb",
        ceil(zref * 10**9),
    )
    return zref + 5 * F(140, 10**9)


def extras():
    exact, m = ensemble(F(41, 10))
    extra = []
    for i, s in enumerate(sigma22):
        a = coeff(i)[0]
        u = list(polypowers(a, 2))
        r = h / 1000
        assert r**2 * dotpoly(exact, u[2]) <= s**2
        assert dotpoly(exact, u[1]) <= 0
        mass = (
            15
            * S
            * (4 * r * dotpoly(m, u[1], True) + r**2 / s * dotpoly(m, u[2], True))
        )
        full = 15 * S / s * (r * mag(a) + 2 * s) ** 2
        zero = (
            9
            * 8
            * r
            * abs(ev(a, F(-4816, 400)))
            * (F(Q + 99, 16 * Q) ** 6 + eps * 2200**6)
        )
        extra.append(d * (2 * eta * mass + eps * full + zero))
    print("new rows Fourier and zero ppb", ceil(occupied(extra) * 10**9))
    return occupied(extra)


def report():
    old = 2 * known()
    new = occupied(sigma22)
    assert old + new + sigma36 < S
    print(
        "140 36 22 total sigma upper ppb",
        *[ceil(v * 10**9) for v in (old, sigma36, new, old + new + sigma36)],
    )
    rho = F(Q, Q - 99 * 1280)
    assert (F(Q + 99, Q)) ** 1280 <= rho
    loss = windows() + extras() + 5 * 140 * 8 * 2 * d * rho * F(1, 16**64) + 9 * 64 * h
    print("extra ppb", ceil(loss * 10**9))
    ua, ub = envelope()
    assert (ua, ub) == (19291433328, 248800)
    for t, a, b, c in triples:
        t, a, b, c = map(F, (t, a, b, c))
        assert a >= 0 and b >= 1 and 5 <= c <= 15 and 0 <= t <= 9
        assert (b - 1) ** 2 <= 4 * (c - 1) * a
        assert (b - t) ** 2 <= 4 * c * (a + 4 * t / 5 - 4)
        ell = b / (2 * c * S)
        assert 0 <= ell <= 2
        intercept = 1 + a - b * b / (4 * c)
        assert intercept >= 0
        intercept += d * rho * c * S * S * (1 + ell**2) + loss
        print("slope", t, "intercept ppb", ceil(10**9 * intercept), "shift", ell)
        if t == 5:
            q = F(ceil((intercept + 5 * h * (ua + ub * 500000)) * 10**9), 10**9)
            fee = F(200, 199) * h * F(5, 3)
            z = F(15037, 25000)
            knee = F(574000000000, 6)
            budget = F(5000000001, 5000000000) * (196750041897 + 62000000000) + F(
                574000000000 * 220, 10**12
            )
            response = fee * ((512000000000 - z * knee) * q + 5 * z * budget / 6)
            print(
                "500k conditional ppb",
                ceil(q * 10**9),
                "earlier slope-six response ppb",
                ceil(response * 10**9),
            )


if __name__ == "__main__":
    report()
