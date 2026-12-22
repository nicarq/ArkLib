import sys
import os
from fractions import Fraction as F
from pathlib import Path
from degree import a, b, S, rr

src = Path(os.environ["SRC"])
sys.path.insert(0, str(src / "pooledcost/periodic"))
import evaluator as ev


def pack(u):
    y = [0] * 128
    for k in range(16):
        y[k] = u[4 * k]
        y[k + 64] = u[4 * k + 64]
        for j in range(1, 4):
            a, b = u[4 * k + j], u[4 * k + 64 + 4 - j]
            y[k + 16 * j] = a + b
            y[k + 64 + 16 * (4 - j)] = b - a
    return y


def plane(E):
    p = {0: []}
    for i in range(64):
        new = {}
        for s, u in p.items():
            for x in [3, 4, 5, 6, 7]:
                v = s + (1 if i % 4 == 0 else 2) * x * x
                if v <= E // 2 and v not in new:
                    new[v] = u + [x]
        p = new
    u = p[E // 2] * 2
    for x in u:
        t = x * ((1 << 32) - 1) // 15
        assert 0 <= t <= (7 * ((1 << 32) - 1) // 15)
        for _ in range(8):
            assert ((t + 8) % 16) - 8 == x
            t = (t - x) // 16
        assert t == 0
    y = pack(u)
    assert ev.split(y) == (E // 2, E // 2)
    return y


def array():
    lo, hi = map(plane, [3908, 7400])
    data = [0] * (3312 * 128) + hi * 512 + lo * 1888
    groups = [[] for _ in range(512)]
    for i in range(3312, 5712):
        e = sum(v * v for v in data[i * 128 : (i + 1) * 128])
        groups[i % 512].append(e)
    V = sum(ev.tariff_bands(groups))
    center = ev.center(data, ev.first)
    enabled, x, m = ev.branches(V, center)
    assert enabled and m == 5
    extra = 4 * sum(t * t for t in pack([-8] * 128))
    assert extra == 57344
    bill = sum(ev.levels[(sum(t) + extra + 49) // 50] for t in groups)
    assert bill >= S
    print("comparison array V, xD, max branch m, enabled, pass bill")
    print(V, x, float(x), m, enabled, bill)
    C = S - a * V
    p = b * V / C
    print("C, p0, rC")
    print(C, p, float(p), rr * C, float(rr * C))
    return rr * C, p


def pow_up(x, k, H=10**35):
    y = F(1)

    def hi(t):
        return F(-((-t.numerator * H) // t.denominator), H)

    while k:
        if k % 2:
            y = hi(y * x)
        x = hi(x * x)
        k //= 2
    return y


def nonnegative(R, p):
    e = F(100309, 10**9)
    delta = F(3163, 50000000)
    q = p + delta
    A = 1 + delta**2 / (p * (1 - p))
    z = q * q / (p * A)
    x = R * delta
    y = R * (z - p)
    B = x * x / (e * (e + y))
    N = 336115
    K = pow_up(A, N)
    assert K < B and 0 < p < q < z < 1
    assert q * q == A * p * z and (1 - q) ** 2 == A * (1 - p) * (1 - z)
    assert K <= F(17317245, 10**7)
    assert x >= F(39589178, 10**11)
    assert y <= F(80195615, 10**11)
    print("N, Delta, A, q, z, x, y, A^N upper, B")
    for t in [N, delta, A, q, z, x, y, K, B]:
        print(t, float(t))


if __name__ == "__main__":
    nonnegative(*array())
