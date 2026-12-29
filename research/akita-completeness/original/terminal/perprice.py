from functools import cache

from tenherm import (
    F,
    M,
    Q,
    ceil,
    dots,
    exp,
    herm,
    log,
    log2,
    moments,
    mul,
    rr,
    upper,
)


@cache
def prep(m):
    sd = 12000
    mom = [v / F(2 * sd) ** i for i, v in enumerate(moments(32, 10, m))]
    root = [1]
    for j in range(m // 2):
        root = mul(root, [F(m // 2 - 1 - 2 * j, 2), 1])
    p = mul(root, root)
    return (
        p,
        dots(p, mom) * rr**1280,
        sum(abs(x) * F(16000 * 2240, sd) ** i for i, x in enumerate(p)),
    )


def part(x, m, bits):
    p, mom, c = prep(m)
    base = 517 * 2240
    return (mom + c / F(2**bits)) / sum(
        v * F(x - base, 12000) ** i for i, v in enumerate(p)
    )


def smooth(x, m, bits):
    return F((M[m] << bits) + 2500000**m, (x - 1376667) ** m << bits)


def section(a, b, m, s):
    step = 2500
    f = part if m < 30 else smooth
    u = upper(s * (a - 1166000))
    g = upper(s * step)
    v = f(a, m, 188) * u
    for x in range(a, b, step):
        v += f(x, m, 188) * u * (g - 1)
        u = F(ceil(u * g * 10**20), 10**20)
    d = f(a, m, 124)
    print(a, b, m, float(v), log(v), -log2(d))
    return v, d


def proof():
    cutoff = 1350000
    s = F(92, 10**6)
    v, _ = herm(32, 10, 92, 1166000, cutoff, 0, depth=10, bits=124)
    core = v / exp(s * (1166000 - 517 * 2240), False)
    assert core <= 1 / upper(F(".094"))
    steps = [(1350000, 1500000, 14), (1500000, 1650000, 16), (1650000, 1950000, 32)]
    low = [section(a, b, m, s) for a, b, m in steps]
    t = F(702, 10**7)
    rare = [section(a, b, m, t) for a, b, m in steps]
    high, err = section(1950000, 2300000, 34, t)
    face = F(12, Q) * upper(s * (1770000 - 1166000 + 229712))
    assert high * upper(F("14.9")) < 1
    assert upper(-F(".094") * F(918, 920)) + sum(z for z, d in low) + face < exp(
        F(".05"), False
    )
    assert 1 + sum(z for z, d in rare) + face + high < exp(F(".051"), False)
    _, v = herm(32, 8, 92, 1166000, 1770000 - 2 * 344960, 0, depth=12, bits=110)
    absolute = F(12, Q) * v + smooth(2300000, 34, 188)
    extra = F(8, 2**137) * (sum(d for z, d in low) + err)
    print(-log(absolute), -log(extra))
    assert (absolute + extra + F(1, 2**155)) * upper(F("95.3")) < 1


if __name__ == "__main__":
    proof()
