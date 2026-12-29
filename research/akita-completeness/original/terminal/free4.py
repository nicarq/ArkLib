from tilted4 import (
    F,
    M,
    Q,
    S,
    W,
    X,
    bigexp,
    cache,
    clip,
    comb,
    density,
    eps,
    explow,
    full,
    g,
    log,
    masses,
    mgf,
    mul,
    powup,
    probability,
    product,
    proj,
    q,
    ranks,
    rho,
    up,
)

assert __debug__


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
def cost(step, don):
    n = len(don)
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


def check(step, L):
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
    fixed = (
        phi * 114688 * 135 / 2
        + 2 * phi
        + td * 2048 * 12152 * F(85, 4)
        + t * 603000000
        + L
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
    print(
        step,
        L,
        float(t * 10**9),
        (log(z.denominator) - log(z.numerator)) / 10,
        -log(float(err)),
        flush=True,
    )
    assert z < (F(Q, bigexp(92)) - err) ** 10
    assert (
        4096**10 * z < (40 * F(Q, bigexp(92)) - 4096 * err) ** 10 if step >= 106 else 1
    )
    assert z < (F(Q, bigexp(92)) - err) ** 10 * F(Q, bigexp(50))


if __name__ == "__main__":
    clip()
    ranks()
    for step, L in [(96, 18), (98, 20), (100, 22), (103, 25), (106, 27), (110, 29)]:
        check(step, L)
