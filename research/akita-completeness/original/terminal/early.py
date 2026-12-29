import sys
from math import comb, log2
from pathlib import Path

from law import F, rec, rr
from law import Q as order
from law import sqrt_up as sroot

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))
import propagate as p
from shift import price as shifted

assert __debug__


def good(x, z):
    k = p.ceil(z)
    return x * p.exp2up(k - z) <= p.ONE**2 << k


def charge(x):
    c = max(0, p.ceil(100000 * (log2(x) - p.BITS)))
    while not good(x, F(c, 100000)):
        c += 1
    return F(c, 100000)


def endpoint():
    loss = F(4 * comb(10, 2), order**2)
    for i in range(-1, 10):
        for z in range(1 if i == -1 else 2):
            start = 320
            if i >= 6 and ((start >> i) & 1) != z:
                start ^= 1 << i
            if i == 6 and z == 0:
                start = 384
            if i == 8 and z == 0:
                start = 240
            n = 16 if start == 240 else 64
            live = [j for j in range(start, start + n) if i == -1 or (j >> i) & 1 == z]
            assert n in (16, 64) and start % n == 0
            assert all(240 <= j % 512 < 512 for j in live)
            assert all(j % 512 >= 272 for j in live) or len(live) == 16
            score = (
                (order - 1)
                * F(order - 1, order - 2) ** 10
                * rec((1,) * len(live), 1, 16)
            )
            loss += score / (order if i != -1 else 1)
    assert loss < F(1, 2**184)
    assert loss * 2**24 < F(1, 2**160)
    assert F(1, 2**160) + sroot(F(2 * 32, 2**184) * F(1001, 1000 * 2**160)) < F(
        101, 100 * 2**160
    )
    assert rr ** (128 * 11) * (1 + F(1, 2**24)) ** (32 * 11) < F(1001, 1000)
    return loss


def early(m, g, a, h, norm=None):
    b = 512 // g
    assert b in (8, 16)

    def f(n, r, t=b):
        if norm is not None:
            assert m == 11 and h == 0
            return charge(shifted(n, r, a, t, norm))
        return charge(p.average(m, n, r, a, t))

    c = f(5, h)
    d = f(5, h + 224)
    fixed = (8 * m + 32) * d + 240 * c
    fee = max(64 * (f(5, h, b // 2) / 2 - c), 16 * (f(5, h + 224, b // 2) / 2 - d), 0)

    def prices(n):
        return [f(n, h + 224 * (n == 4) + r) for r in range(0, 14400, 50)]

    l = prices(4)
    z = prices(5)
    knots = [224 * i * i for i in range(9)]
    vals = [l[p.up(x, 50)] for x in knots]
    for j in range(2, 9):
        vals[j] = max(
            vals[j],
            vals[j - 1]
            + (vals[j - 1] - vals[j - 2])
            * F(knots[j] - knots[j - 1], knots[j - 1] - knots[j - 2]),
        )

    def interp(x):
        j = next(i for i in range(1, 9) if knots[i] >= x)
        return vals[j - 1] + (vals[j] - vals[j - 1]) * F(
            x - knots[j - 1], knots[j] - knots[j - 1]
        )

    delta = max(y - interp(max(50 * i - 49, 0)) for i, y in enumerate(l))
    vals = [v + delta for v in vals]
    slopes = [(vals[i + 1] - vals[i]) / (knots[i + 1] - knots[i]) for i in range(8)]
    assert min(slopes) >= 0 and slopes == sorted(slopes)
    assert all(y <= interp(max(50 * i - 49, 0)) for i, y in enumerate(l))
    u = F(20 - m, 8)

    def M(k):
        return (
            F(sum(p.exp2up(u * k * vals[abs(i)]) for i in range(-8, 8)), 16 * p.ONE)
            ** 8
        )

    cap = F(p.exp2up(8 * u * vals[-1]), p.ONE)
    fixedword = F(p.exp2up(u * (vals[-1] + vals[1] + 6 * vals[0])), p.ONE)

    def lower(x):
        k = p.ceil(x)
        return F(p.ONE << k, p.exp2up(k - x))

    assert fixedword <= (sum(lower(u * vals[abs(i)]) for i in range(-8, 8)) / 16) ** 8
    total = rr**5 * M(5) * M(1) ** 3 + F(81, order) * cap**8
    Jensen = charge(p.ceil(p.ONE * total))
    price = F(39, 40) * a * g - fixed - fee - Jensen
    print(
        m,
        g,
        a,
        h,
        "base,fee,delta,Jensen,available",
        *[round(float(v), 5) for v in [fixed, fee, delta, Jensen, price]],
        flush=True,
    )
    print(
        "first80",
        *[
            float(80 * z[p.up(v, 50)])
            for v in (4816, 5250, 5600, 6000, 6750, 7250, 8000)
        ],
        flush=True,
    )
    print("knots", *[round(float(v), 5) for v in vals], flush=True)
    return z, price


if __name__ == "__main__":
    endpoint()


def total(g, a, B, target, folders=(), norm=None):
    z, price = early(11, g, a, 3250 if norm is None else 0, norm)
    assert F(2, 2**160) > F(1001, 1000 * 2**160) + sroot(
        F(2 * 32, 2**184) * F(1001, 1000 * 2**160)
    )
    assert rr**128 < F(1001, 1000)
    assert F(39, 40) ** 4096 < F(1, 2**149)
    assert price >= B + target
    assert F(512, 2**162) + F(1, 2**160) < F(512, 2**161)
    value = (
        F(1, 2**151)
        + F(1, 2**160)
        + F(101, 100) ** 4
        * (
            F(1, 2**155)
            + F(512, 2**161)
            + F(1, 2**target)
            + F(1, 2**148)
            + F(512, 2**160)
            + F(88 * 2, 2**160)
        )
        + F(39, 40) ** 4096
    )
    print("budget", g, B, target, float(value * 2 ** (target - 1)), flush=True)
    assert value < F(1, 2 ** (target - 1))
    for folder in folders:
        bills = []
        for path in Path(folder).glob("iid*/L3_n0_input.i8"):
            x = memoryview(path.read_bytes()).cast("b")[3072 * 128 : 3152 * 128]
            assert len(x) == 80 * 128
            bills.append(
                sum(
                    z[p.up(sum(t * t for t in x[i * 128 : i * 128 + 128]), 50)]
                    for i in range(80)
                )
            )
        assert len(bills) == 48 and max(bills) <= B
        print("max profile", folder, float(max(bills)))


if __name__ == "__main__":
    total(32, F(17, 2), 36, 146, sys.argv[1:])
    total(64, F(5), 75, 146, sys.argv[1:])
    total(32, F(17, 2), 56, 146, sys.argv[1:], 6500)
    total(32, F(17, 2), 44, 146, sys.argv[1:], 7500)
    total(64, F(5), 79, 146, sys.argv[1:], 8000)
    total(64, F(5), 43, 146, sys.argv[1:], 9750)
