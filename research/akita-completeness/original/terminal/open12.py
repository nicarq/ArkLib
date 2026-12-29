from functools import cache

from tenherm import F, dots, exp, herm, log, moment, moments, mul, rr, scalar, upper

assert __debug__
N = 12 * 115248
Q = (2**32 - 99) ** 4
m = 34
BASE = 2688 * 608
den = moment(m, 12, 40271, 989)[m] + F((2688 * 989) ** m, 2**189) + F(280000**m, 2**124)
assert moment(m, 11, 40271, 989)[m] <= 58000**m


@cache
def prepare(d):
    mom = [v / F(24000) ** i for i, v in enumerate(moments(32, 12, d))]
    assert mom[-1] * rr**1536 < F(50000, 12000) ** d
    root = [1]
    for j in range(d // 2):
        root = mul(root, [F(d // 2 - 1 - 2 * j, 2), 1])
    p = mul(root, root)

    def a(x):
        return sum(abs(v) * F(x, 12000) ** i for i, v in enumerate(p))

    return p, dots(p, mom) * rr**1536 + a(12 * 224 * 16000) / 2**189 + a(
        3634000
    ) / 2**124


def t(x, d=m):
    if d == m:
        return den / (x - BASE) ** m
    p, q = prepare(d)
    return q / sum(v * F(x - 517 * 2688, 12000) ** i for i, v in enumerate(p))


def cost(a, b, d, u):
    return max(t(x, d) * upper(u * (x - N)) for x in (a, b))


def low(step):
    b, n, u, c, depth = 32, 12, N, 1740000, 16
    wiener = 38000 if b == 64 else 16000
    base = 224 * n * (517 if b == 32 else F(3423, 2))
    sd = F(28000 if b == 64 else 12000)
    mom = [x / (2 * sd) ** i for i, x in enumerate(moments(b, n, depth))]
    end = F(c + 4 * 224 * n - base, sd)
    scale = sd * F(step, 10**6)
    nodes = [F(2 * i - depth // 2 + 1, 2) for i in range(depth // 2)]
    a = F(wiener * n * 224, sd)
    den = rr ** (128 * n)

    def correction(v):
        return sum(
            abs(x) * (F(a**i, 2**189) + F(F(3634000, 12000) ** i, 2**124))
            for i, x in enumerate(v)
        )

    common = [1]
    for z in nodes:
        common = mul(common, [-z, 1])
    poly = mul(common, common)

    def ev(x):
        return dots(poly, [x**i for i in range(depth + 1)])

    cutoff = F(c - base, sd)
    assert end > cutoff > max(nodes)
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
    return total * upper(F(step, 10**6) * (base - u))


def proof():
    for d in (16, 18):
        assert moments(32, 11, d)[-1] * rr**1408 < 100000**d
    _, h = herm(32, 9, 90, N, 2240000 - 3 * 344960, 0, depth=10, bits=110)
    ex = t(2570000) + 12 * h / Q + F(1, 2**140)
    print("absolute", -log(ex), -log(ex) / log(2))
    assert ex * 2**136 < 1
    costs = (1348, 978, 775, 943, 712, 841, 808, 743, 681, 622)
    for step, L in zip((100, 82, 70, 80, 66, 74, 72, 68, 64, 60), costs):
        u = F(step * 9, 10**7)
        f = F(12, Q) * upper(u * (2240000 - N))
        a = low(F(9 * step, 10))
        r = cost(1740000, 1875000, 18, u)
        z = cost(1875000, 2260000, 34, u)
        b = cost(2260000, 2570000, 34, u)
        assert a + r + z + f < exp(F(L, 1000), False)
        if step == 60:
            assert b * upper(F("30.91")) < 1
        print(step, log(a + r + z + f), log(b))


if __name__ == "__main__":
    proof()
