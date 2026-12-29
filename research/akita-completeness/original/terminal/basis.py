from first import F, charge, divergence, geometry, major, order, p, rr, shifted

assert __debug__


def distribution(weights):
    q = [1]
    for w in weights:
        r = [0] * (len(q) + 64 * w)
        for j, c in enumerate(q):
            for i in range(-8, 8):
                r[j + w * i * i] += c
        q = r
    assert sum(q) == 16 ** len(weights)
    return q


def upper(x):
    return F(p.exp2up(x), p.ONE)


def logup(x):
    return charge(p.ceil(x * p.ONE))


def row(l, s):
    def m(n, r=0):
        q = distribution([1] * n)
        return sum(v * upper(s * l(56 * (i + r))) for i, v in enumerate(q)) / sum(q)

    uniform = m(4) ** 8
    one = m(3, 64) * m(3, 1) * m(3) ** 6
    constant = upper(s * (l(14336) + l(224) + 6 * l(0)))
    cap = upper(8 * s * l(14336))
    return logup(rr**4 * max(uniform, one, constant) + F(81, order) * cap)


def prices(g, a, norm, t, target):
    b = 512 // g
    assert b in (8, 16)

    def f(n, r, k=b):
        return charge(shifted(n, r, a, k, norm))

    c, d = f(5, 0), f(5, 224)
    fee = max(0, 64 * (f(5, 0, b // 2) / 2 - c), 16 * (f(5, 224, b // 2) / 2 - d))
    base = 120 * d + 240 * c + fee
    l, z = [
        major([f(n, r + 224 * (n == 4)) for r in range(0, 14450, 50)]) for n in (4, 5)
    ]
    four = t * row(l, 4 / t) + (1 - t) * row(l, 5 / (1 - t))
    q = distribution([1, 2, 2, 2] * 2)
    five = (
        80 * t * logup(sum(v * upper(z(16 * i) / t) for i, v in enumerate(q)) / sum(q))
    )
    profit = F(39, 40) * g * a - base - four - five
    print(
        g,
        a,
        norm,
        t,
        *(round(float(v), 7) for v in [base, four, five, profit]),
        flush=True,
    )
    assert profit >= target


def checks():
    geometry()
    divergence()
    assert all(
        next(b for b in range(66, 109) if (256 * b + c - 16768) % 11 == 0) <= 76
        for c in range(256)
    )
    assert 256 * 48 == 12 * 1024 and 64 * 32 == 2 * 1024
    assert rr ** (2048 * 1024) < F(105, 100)
    loss = F(101, 100)
    cost = (
        F(1, 2**151)
        + F(1, 2**160)
        + F(1, 2**969)
        + 2 * loss * F(1, 2**157)
        + loss**6
        * (
            F(1, 2**155)
            + F(512, 2**161)
            + F(105, 100 * 2**146)
            + F(1, 2**148)
            + F(512, 2**160)
            + F(176, 2**160)
        )
        + F(39, 40) ** 4096
    )
    assert cost < F(1, 2**145)


if __name__ == "__main__":
    checks()
    for n, target in [(7500, 160), (9000, 152), (9300, 149), (9500, 146)]:
        prices(32, F(61, 8), n, F(57, 100), target)
