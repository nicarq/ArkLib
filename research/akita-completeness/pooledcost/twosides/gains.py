import itertools
import math
import sys
from fractions import Fraction as F
from pathlib import Path
from math import comb, factorial

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "digits"))
from spectrum import GRID, cos, digits

Q = 2**32 - 99
R = 10**16
S = 2**98


def up(a, b):
    return -(-a // b)


def bounds(i):
    if i % 128 == 0:
        z = (R, 0, -R, 0)[i // 128 % 4]
        return z, z
    a, b = cos(i)
    return a * R // GRID, up(b * R, GRID)


def power(x, k, top=True):
    assert 0 <= x <= R
    f = up if top else lambda a, b: a // b
    y = R
    while k:
        if k % 2:
            y = f(y * x, R)
        k //= 2
        x = f(x * x, R)
    return y


def exp_cert(a, bound):
    return bound * sum(a**k / factorial(k) for k in range(70)) > 1


def middle():
    support = [n for n in range(256) if digits(n)[1] == -8]
    assert support == list(range(120, 136))
    a = []
    for j in range(129):
        lo, hi = map(sum, zip(*(bounds(2 * j * n) for n in support)))
        a.append((F(lo, 256 * R), F(hi, 256 * R)))
    assert a[0] == (F(1, 16), F(1, 16))
    assert all(a[j] == (0, 0) or a[j][0] <= 0 <= a[j][1] for j in range(16, 129, 16))
    for j in range(1, 16, 2):
        assert a[j][1] + a[j + 1][1] <= 0
    assert all(a[j][1] < 0 for j in range(1, 16, 2))
    assert all(a[j][0] > 0 for j in range(2, 16, 2))
    assert exp_cert(F(120**2, 2 * 2100), F(7, 200))
    assert exp_cert(F(1929**2, 2 * 54560), F(1, 10**14))
    maxv = (F(), None)
    for v in range(2100, 54561, 100):
        m = [
            sum(
                2
                * max(map(abs, a[j]))
                * power(max(map(abs, bounds(2 * j * u))), v // (u * u))
                / R
                for j in range(17, 128)
                if j % 16
            )
            for u in range(1, 5)
        ]
        theta1 = F(power(bounds(2 * 4)[0], up(v + 99, 16), False), R)
        theta2 = F(power(bounds(4)[1], v), R)
        val = F(1, 16) + 2 * a[1][1] * theta1 + 2 * a[2][1] * theta2 + max(m)
        if val > maxv[0]:
            maxv = (val, v)
    print(
        "middle maximum rounded up at 1e-9 and variance bin start",
        up(maxv[0].numerator * 10**9, maxv[0].denominator),
        maxv[1],
    )
    assert maxv[0] < F(74, 1000)
    return F(74, 1000)


def layers():
    rem = S
    rows = []
    for k in range(31, 0, -1):
        if not rem:
            break
        n = max(i for i in range(k, 129) if comb(i, k) <= rem)
        rows.append((n, k, comb(n, k)))
        rem -= comb(n, k)
    assert not rem and len(rows) == 30 and rows[0][:2] == (126, 31)
    return rows


def signs(t):
    def classify(u):
        return (u + 8) % 16 - 8

    if not t:
        return 0
    losses = []
    for xs in itertools.combinations_with_replacement(range(1, 5), t):
        offsets = [
            sum(e * x for e, x in zip(es, xs))
            for es in itertools.product((-1, 1), repeat=t)
        ]
        losses.extend(
            F(sum(64 - classify(x + z) ** 2 for x in offsets), 2**t) for z in range(16)
        )
    return min(losses)


def gains():
    rows = layers()
    for t in range(4):
        kraw = sum((-1) ** j * comb(t, j) * comb(126 - t, 31 - j) for j in range(t + 1))
        assert kraw > 0
    assert 32 * (1 - F(comb(126, 31), S)) < 4
    assert all(sum(64 - digits(t)[0] ** 2 for t in (j, j + 8)) >= 64 for j in range(16))
    assert set(min(a % 8, (-a) % 8) for a in range(16) if a % 8) == set(range(1, 5))
    g = [signs(t) for t in range(5)]
    print("sign gain by number of hits", *g)
    a = []
    for d in range(1, 5):
        num = 0
        for n, k, w in rows:
            if n <= 16:
                continue
            A = [
                sum(comb(s, j) * comb(n - s, k - j) * g[j] for j in range(s + 1))
                for s in range(d + 1)
            ]
            assert all(d * A[j] >= j * A[d] for j in range(d + 1))
            num += (224 - 2 * (128 - n)) * A[d]
        a.append(num / S)
    print("weighted nonbinary gains by d", *[float(x) for x in a])
    swap = F(
        sum(max(0, 224 - 4 * (128 - n)) * 64 * comb(n - 2, k - 1) for n, k, w in rows),
        S,
    )
    print("weighted mixed binary gain", float(swap))
    assert swap > a[-1] and all(4 * x >= i * a[-1] for i, x in enumerate(a, 1))
    return math.floor(a[-1])


def rank():
    p = F(sum(comb(121, j) for j in range(24, 32)), S)
    print("7 support constraints bound", float(p))
    assert p < F(314, 1000)
    return p


def main():
    middle()
    g = gains()
    p = rank()
    assert g >= 2149 and 1 - p >= F(686, 1000)
    for t in range(16):
        assert digits(t)[0] ** 2 * R <= 32 * (R - bounds(32 * t)[1])


if __name__ == "__main__":
    main()
