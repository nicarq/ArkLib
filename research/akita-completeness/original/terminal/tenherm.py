from bias import (
    F,
    Q,
    ceil,
    comb,
    dots,
    exp,
    log,
    log2,
    moments,
    mul,
    rr,
    scalar,
    wiener,
)
from signtier import upper
from tail3 import test_grid

assert __debug__


def herm(b, n, step, u, c, tailbits, logsave="0", depth=18, bits=188):
    wiener = 38000 if b == 64 else 16000
    base = 224 * n * (517 if b == 32 else F(3423, 2))
    sd = F(28000 if b == 64 else 12000)
    mom = [x / (2 * sd) ** i for i, x in enumerate(moments(b, n, depth))]
    end = F(c + 4 * 224 * n - base, sd)
    scale = sd * F(step, 10**6)
    nodes = [F(2 * i - depth // 2 + 1, 2) for i in range(depth // 2)]
    a = F(wiener * n * 224, sd)
    err = F(1, 2**bits)
    den = rr ** (128 * n)

    def correction(v):
        return err * sum(abs(x) * a**i for i, x in enumerate(v))

    common = [1]
    for z in nodes:
        common = mul(common, [-z, 1])
    poly = mul(common, common)

    def ev(x):
        return dots(poly, [x**i for i in range(depth + 1)])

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
    return total, tail


def moment(m, n=10, V=46000, B=1120):
    M = [1] + [0] * m

    def mul(a, b):
        return [
            sum(comb(i, j) * a[i - j] * b[j] for j in range(i + 1))
            for i in range(m + 1)
        ]

    for w, c in [(1, 32 * n), (2, 96 * n)]:
        x = [1, 0] + [V * B ** (k - 2) * w**k for k in range(2, m + 1)]
        while c:
            if c % 2:
                M = mul(M, x)
            x = mul(x, x)
            c //= 2
    return M


M = moment(36)


def T(x):
    return min(
        F((M[m] << 188) + 2500000**m, (x - 1376667) ** m << 188) for m in (32, 34, 36)
    )


def cost(start, end, s):
    step = 2500
    assert (end - start) % step == 0
    z = T(start) * upper(s * (start - 1166000))
    growth = upper(s * step)
    u = upper(s * (start - 1166000))
    for x in range(start, end, step):
        z += T(x) * u * (growth - 1)
        u = F(ceil(u * growth * 10**20), 10**20)
    return z


def check():
    test_grid()
    assert wiener(32) <= 16000
    assert F(8, Q) < F(1, 2**124)
    assert F(7, Q * (2**63)) + F(700, Q**2) < F(1, 2**188)
    assert Q > 2**126
    assert F(826000 * 10, 6) <= 1376667
    assert upper(F(".05")) + upper(F("-14.9")) < exp(F(".051"), False)
    s = F(92, 10**6)
    w = F(702, 10**7)
    v, _t = herm(32, 10, 92, 1166000, 1650000, 0)
    _, fallback = herm(32, 10, 92, 1166000, 1430000, 0, depth=12, bits=124)
    core = v / exp(s * (1166000 - 517 * 2240), False)
    bad = F(6, Q) * upper(s * (1430000 - 1166000 + 229712))
    extra = T(2300000) + F(6, Q) * fallback
    r = cost(1650000, 1950000, s)
    high = cost(1950000, 2300000, w)
    print(float(core), float(bad), float(r), log(high), log(extra))
    print("log", log(core + r + bad))
    assert core + r + bad <= exp(F(".05"), False)
    assert high * upper(F("14.9")) < 1
    assert extra * upper(F("95.3")) < 1


if __name__ == "__main__":
    check()
