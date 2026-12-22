from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import comb, ceil
import os
from pathlib import Path
import sys
from hashlib import sha256

src = Path(os.environ["SRC"])
assert (
    sha256((src / "pooledcost/Statement.lean").read_bytes()).hexdigest()
    == "0da1e9c570275d54f19a5f0abcb4e2fd7933ac2f49b7409eee527780c66e59b0"
)
sys.path.insert(0, str(src / "digits"))
from spectrum import cos, GRID

S = 10**15
Q = 2**32 - 99
RHO = F(2**32, Q) ** 512
SELECT = F(1003291, 1000000)


def upward(x):
    return -((-x.numerator) // x.denominator)


def cos_bound(t):
    if t % 128 == 0:
        v = (S, 0, -S, 0)[t // 128 % 4]
        return v, v
    l, r = cos(t)
    return l * S // GRID, -(-r * S // GRID)


def exp_upper(x):
    a = b = F(1)
    for i in range(1, 36):
        a *= x / i
        b += a
    return upward(S / b)


def obs(j):
    k = j % 64 // 4
    l = j % 4
    if l == 0:
        return (k + 64 * (j // 64),)
    if j >= 64:
        l = 4 - l
    return (k + 16 * l, k + 128 - 16 * l)


def rate(rot, k):
    t = (rot - k) % 128
    return 245 if t < 121 else 190 if t < 126 else 0


def geometry():
    assert all(
        sum(k in obs(j) for j in range(128)) == (1 if k // 16 in (0, 4) else 2)
        for k in range(128)
    )
    out = []
    for r in range(128):
        a = [min(rate(r, k) for k in obs(j)) * len(obs(j)) for j in range(128)]
        W = sum(a)
        Z = sum(a[::4])
        for t in range(8):
            assert sum(a[t * 16 : t * 16 + 16]) >= 11 * max(a[t * 16 : t * 16 + 16])
        for j in range(0, 16, 4):
            assert Z >= 3 * sum(a[j::16])
        out.append((W, Z))
    assert min(x for x, _ in out) == 51820 and min(x for _, x in out) == 7075
    return Counter(out)


def layers():
    rank = 2**98
    for k in range(31, 0, -1):
        if rank == 0:
            break
        n = max(a for a in range(k, 129) if comb(a, k) <= rank)
        rank -= comb(n, k)
        yield n, k
    assert rank == 0


def eligible(excluded):
    c = Counter()
    for n, k in layers():
        v = min(n, excluded)
        for j in range(k + 1):
            c[j] += comb(v, k - j) * comb(n - v, j)
    assert sum(c.values()) == 2**98
    return c


def g_loss(h, y):
    y %= 4
    if h == 4:
        return F(y % 2)
    if h == 2:
        return F(y % 2, 2)
    if y == 2:
        return F(1, 2)
    if y % 2 == 1:
        return F(14644, 100000)
    return F(0)


def check_packing():
    for h in range(1, 8):
        divisor = h & -h
        for a in range(16):

            def ab(x):
                return F(max(map(abs, cos_bound(32 * h * x))), S)

            assert 1 - ab(a) >= g_loss(divisor, a) * (1 if h == 4 else F(1, 2))
            if h == 4:
                continue
            for b in range(16):
                assert 2 - ab(a + b) - ab(a - b) >= g_loss(divisor, a) + g_loss(
                    divisor, b
                )


def trig_upper(terms, den):
    l = r = 0
    for a, t in terms:
        assert a >= 0
        p, q = cos_bound(t)
        l += a * p
        r += a * q
    return upward(F(max(abs(l), abs(r)), den))


def coefficients(h, d):
    w = F(7075, 1000) if h == 4 else F(51820, 2000)
    f = [exp_upper(w * g_loss(h, (i + 8) // 16) / d) for i in range(64)]
    assert all(v == f[-1 - i] for i, v in enumerate(f))
    a = [
        trig_upper(((v, 4 * (2 * i + 1) * k) for i, v in enumerate(f)), 64 * S)
        for k in range(64)
    ]
    D = [
        min(S, trig_upper(((1, 8 * (2 * i + 1) * k) for i in range(-4, 4)), 8))
        for k in range(64)
    ]
    return a, D


@lru_cache(None)
def estimate(h, d, slots):
    assert slots in (1, 2)
    assert 1 <= d <= (3 if h == 4 else 11)
    a, D = coefficients(h, d)
    b = [upward(F(sum(x * u**t for x, u in zip(a, D)), S**t)) for t in range(32)]
    per = []
    for j in range(32):
        m = j // 2 if slots == 1 else j
        per.append(
            upward(
                F(
                    sum(comb(m, t) * b[t] ** d for t in range(m + 1)),
                    2**m * S ** (d - 1),
                )
            )
        )
    mass = eligible(23 if h == 4 else 16)
    return upward(RHO * sum(v * per[j] for j, v in mass.items()) / (2**98))


def best(h, slots):
    if h == 8:
        return S, 0
    return min((estimate(h, d, slots), d) for d in range(1, 4 if h == 4 else 12))


def hinge(t, slots):
    z = [max(0, 224 * ((x + 8) % 16 - 8) ** 2 - t) for x in range(16)]
    return sum(
        F(
            trig_upper(((u, 32 * k * i) for i, u in enumerate(z)), 16)
            * best(k & -k, slots)[0],
            S**2,
        )
        for k in range(1, 16)
    ) + F(sum(z), 16)


if __name__ == "__main__":
    check_packing()
    print(geometry())
    for slots in [1, 2]:
        print("slots", slots)
        for h in [1, 2, 4]:
            print(h, best(h, slots))
        for k in range(9):
            t = 224 * k * k
            v = hinge(t, slots)
            print(
                "threshold",
                t,
                "raw",
                ceil(v),
                "selected",
                min(14336 - t, ceil(SELECT * v)),
            )
