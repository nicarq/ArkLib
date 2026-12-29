import sys
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parents[1] / "l3"))

from fractions import Fraction as F
from functools import cache
from itertools import pairwise
from math import ceil, comb

from certificate import cos_range
from coherent import P, pp

assert __debug__
scale = 10**24
step = F(1, 20)
op = (0, 3234, 6468, 8345, 9656)
second = (0, 3234, 6468, 6655, 6161)
caps = {
    3: [2330, 4660, 5290, 5690, 5952],
    4: [2710, 5080, 5590, 6060, 6500, 6920, 7320, 7710, 7936],
}


def mul(x, y):
    return (x * y + scale - 1) // scale


def upper(x):
    return ceil(pp.upper(x) * scale)


@cache
def fields(n, R):
    c = cos_range(256 // n)[0]
    a = [step * max(map(abs, cos_range(512 * j // n))) / c for j in range(n)]
    up = [upper(x) for x in a]
    down = [upper(-x) for x in a]
    high = low = [scale] * n
    out = []
    for _ in range(int(R / step) + 1):
        e = [scale] + [0] * 31
        for x, y in zip(high, low, strict=True):
            z = (x + y + 1) // 2
            for i in range(31, 0, -1):
                e[i] += mul(z, e[i - 1])
        out.append(e)
        high = [mul(x, y) for x, y in zip(high, up, strict=True)]
        low = [mul(x, y) for x, y in zip(low, down, strict=True)]
    return out


def mgf(t, k):
    n = 128 // k
    R = 17 if k == 1 else 28
    t *= k
    b = step**2 / (4 * t)
    a = int(scale / pp.upper(-b))
    inc = a
    p = scale
    vals = []
    for xs in fields(n, R):
        vals.append([(x * scale + p - 1) // p for x in xs])
        p = p * inc // scale
        inc = (inc * a // scale) * a // scale
    d = R / (2 * t) - 31
    assert d > 0
    tail = pp.upper(31 * R - R**2 / (4 * t)) * (R + 1 / d) / (2 * t * d)
    assert scale * comb(n, 31 if n == 128 else 16) * tail <= 1
    factor = pp.upper(b / 4) * step**2 / (12 * t)
    price = []
    for i in range(32):
        cost = sum(
            (3 * j + 1) * x[i] + (3 * j + 2) * y[i]
            for j, (x, y) in enumerate(pairwise(vals))
        )
        price.append(ceil(cost * factor) + 1)
    a = [scale] + [0] * 31
    for _ in range(k):
        a = [sum(mul(a[j], price[i - j]) for j in range(i + 1)) for i in range(32)]
    return pp.lg(F(a[-1], scale * 2**98))


def inflation(t):
    w = 2 * t * F(85, 4) / 10**6
    assert 0 < 2 * w * op[4] < 1
    return (
        t
        * 12152
        * F(85, 4)
        * sum(
            m * n * w * p * second[n] / (1 - w * p * op[n])
            for m, n, p in [(144, 3, 1), (352, 4, 1), (16, 4, 2)]
        )
        / (2 * 10**6)
    )


def prove():
    total = 0
    for m, X, t, u, A, B in [
        (3, 3600, ".1", ".05", "40.49", "22.55"),
        (4, 4000, ".075", ".045", "22.94", "17.17"),
    ]:
        p = caps[m]
        s = p[0]
        assert s < X < 2 * s
        assert op[m] > F(7, 4) * X
        assert (op[m] - F(7, 4) * X) ** 2 >= (F(7, 4) * (2 * s - X)) ** 2 + F(
            1, 4
        ) * s * (X - s)
        mass = 0
        for k, z, r, limit in [(1, F(t), s, F(A)), (4, F(u), X, F(B))]:
            M = mgf(z, k)
            print(m, k, float(M), flush=True)
            assert limit >= M
            mass += 64 // k * pp.upper(m * limit - z * r)
        assert p[-1] == 64 * 31 * m
        for k, r in enumerate(p[:-1], 1):
            if r == k * s:
                continue
            h = m * k
            x = r / F("33.6")
            assert x > h
            mass += comb(64, k) * pp.upper(h - x) * (x / h) ** h
        inc = [v - w for v, w in zip(p, [0, *p[:-1]], strict=True)]
        assert inc == sorted(inc, reverse=True) and inc[-1] > 0
        assert 2 * F(13, 4) ** 2 * sum(v * v for v in inc) <= 12152 * m * second[m]
        total += 40 * comb(6, m) * mass
    print(float(total * 2**144), float(inflation(P.theta)))
    assert total * 2**144 < 1 and inflation(P.theta) < F(".651")
    assert all(
        i * second[i] < (i + 1) * second[i + 1] and op[i] < op[i + 1] for i in range(4)
    )


if __name__ == "__main__":
    prove()
