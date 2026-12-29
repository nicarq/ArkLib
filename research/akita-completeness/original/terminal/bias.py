from law import F, Q, cache, ceil, comb, exp, log, log2, rr

assert __debug__


def wiener(b):
    pi = F(314, 100)
    assert exp(F(694, 1000), False) > 2 and exp(F(51, 10), False) > 156
    assert (3 + 2 * 31 * F(694, 1000)) / pi + F(1, 4) < 15
    assert F(22, 7) / (6 * (1 - F(22, 7) ** 2 / 24)) < 1
    total = 0
    for k in range(5 if b == 64 else 6):
        n = b**k
        for r in range(1, b):
            x = pi * F(min(r, b - r), b)
            s = x - x**3 / 6 + x**5 / 120 - x**7 / 5040
            assert s > 0
            if k == 0:
                u = F(99 * r, b)
                total += (1 + 15 * min(1, F(22, 7) * abs(u - round(u)))) / (2 * s * s)
                continue
            h = 1 + (n.bit_length() - 2) * F(694, 1000)
            first = (1 + 15 * min(1, F(312 * r, n * b))) * b / (s * pi * r)
            tail = ((h + 15 * min(h, F(61, 10))) / pi + 2 + F(8, n)) / s
            total += first + tail
    print(b, "wiener", float(total))
    return ceil(total)


def add(x, y):
    return [
        (x[i] if i < len(x) else 0) + (y[i] if i < len(y) else 0)
        for i in range(max(len(x), len(y)))
    ]


def mul(x, y):
    q = [0] * (len(x) + len(y) - 1)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            q[i + j] += a * b
    return q


def scalar(x, s):
    return [s * a for a in x]


def conv(a, b):
    return [
        sum(comb(k, i) * a[i] * b[k - i] for i in range(k + 1)) for k in range(len(a))
    ]


def power(a, k):
    if not k:
        return [1] + [0] * (len(a) - 1)
    h = power(a, k // 2)
    return conv(h, conv(a, h)) if k % 2 else conv(h, h)


@cache
def moments(b, n, m):
    l = 6 if b == 32 else 5
    v = [2 * x * x - (171 if b == 32 else 683) for x in range(-b // 2, b // 2)]
    raw = [F(sum(x**i for x in v), b) for i in range(m + 1)]
    return conv(
        power(raw, l * n * 32),
        power([x * (2**i) for i, x in enumerate(raw)], l * n * 96),
    )


def dots(pol, mom):
    return sum(x * y for x, y in zip(pol, mom))


def herm(b, n, step, u, c, tailbits, logsave="0"):
    wiener = 38000 if b == 64 else 16000
    base = 224 * n * (517 if b == 32 else F(3423, 2))
    sd = F(28000 if b == 64 else 9400)
    mom = [x / (2 * sd) ** i for i, x in enumerate(moments(b, n, 12))]
    end = F(c + 4 * 224 * n - base, sd)
    scale = sd * F(step, 10**6)
    nodes = [-F(17, 5), -F(19, 10), -F(3, 5), F(3, 5), F(19, 10), F(17, 5)]
    a = F(wiener * n * 224, sd)
    err = F(8, Q)
    den = rr ** (128 * n)

    def correction(v):
        return err * sum(abs(x) * a**i for i, x in enumerate(v))

    common = [1]
    for z in nodes:
        common = mul(common, [-z, 1])
    poly = mul(common, common)

    def ev(x):
        return dots(poly, [x**i for i in range(13)])

    cutoff = F(c - base, sd)
    assert end > cutoff > max(nodes)
    tail = (den * dots(poly, mom) + correction(poly)) / ev(cutoff)
    terms = [(end, scalar(poly, 1 / ev(end)))]
    for z in nodes:
        v = [1]
        t = 0
        for x in nodes:
            if x != z:
                v = mul(v, scalar([-x, 1], 1 / (z - x)))
                t += 2 / (z - x)
        v = mul(mul(v, v), scalar([-end, 1], 1 / (z - end)))
        t += 1 / (z - end)
        v = mul(v, [1 - (scale - t) * z, scale - t])
        terms.append((z, v))
    total = 0
    for z, v in terms:
        factor = den * dots(v, mom) + correction(v)
        total += factor * (
            exp(scale * z, factor > 0) if z > 0 else 1 / exp(-scale * z, factor < 0)
        )
    target = F(step, 10**6) * (u - base)
    print(
        b,
        n,
        step,
        u,
        c,
        "tail exponent",
        round(-log2(tail), 2),
        "extra log saved",
        round(float(target) - log(total), 4),
        flush=True,
    )
    assert tail < F(1, 2**tailbits)
    assert total < exp(target - F(logsave), False)


if __name__ == "__main__":
    assert wiener(32) < 16000 and wiener(64) < 38000
    herm(32, 6, 180, 740000, 895000, 42)
    herm(64, 4, 80, 1700000, 2040000, 40)
    herm(64, 4, 103, 1580000, 1710000, 21)
    herm(64, 4, 103, 1624000, 1820000, 30)
    assert F(3, Q) * exp(F(180, 10**6) * (895000 - 740000 + 344960 - 115248), True) < F(
        1, 100
    )
    skipped = F(1, 2**52) / exp(F("90.83") - F(103, 10**6) * 196000, False)
    fallback = F(1, Q) / exp(65 - F(60, 10**6) * 196000, False)
    assert skipped + fallback + F(1, 2**146) + 1 / exp(F("95.992"), False) < F(
        72, 100 * 2**138
    )
    for u, c, k in [
        (705000, 800000, 31),
        (710000, 825000, 35),
        (725000, 850000, 38),
        (740000, 875000, 40),
        (755000, 895000, 42),
    ]:
        herm(32, 6, 200, u, c, k)
        assert F(3, Q) * exp(F(200, 10**6) * (c - u + 344960 - 115248), True) < F(
            1, 100
        )
