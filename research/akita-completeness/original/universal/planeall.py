from functools import cache
from math import factorial

from alllow import F, eta, final_cases, geometries, product, q, runs
from spanrun import data
from spectralbill import quantile

assert __debug__


@cache
def ranks(j, t, e, axis):
    mode = int(e == 1 and not axis)
    if j < 4:
        a = 60 * j + 10 + 10 * mode + t - axis
        prices = list(map(min, data[a], data[a + 30]))
    else:
        mode = 2 if e == 2 else mode
        a = 60 * (j - 4) + mode * 10 + t - axis
        prices = list(map(min, runs[a], runs[a + 30]))
    values = []
    for r in range(min(8 if j < 4 else 4, t - axis) + 1):
        if j < 4:
            high = 0 if r <= 1 else r - 1 - (r >= 4) + (j in (1, 2))
        else:
            high = min(2, max(0, r - 1))
        for z in range(high + 1):
            bounds = {}
            for d in range(65):
                for k in range(max(0, d - axis - t - z), prices[d] + 1):
                    bounds[k] = max(min(t + z + k, d), bounds.get(k, 0))
            values.append((r, z, bounds))
    return values


def remaining():
    left = set()
    for x, y, e, f, g in product(
        range(1, 10), range(1, 10), range(3), range(2), range(2)
    ):
        h = x + y - e
        if min(x, y) < e or h > 16 or (e == 2 and not f * g) or max(x - f, y - g) > 8:
            continue
        for j in range(24):
            for (r, z, a), (s, w, b) in product(ranks(j, x, e, f), ranks(j, y, e, g)):
                if min(r + e - x, s + e - y) > 0 or max(z, w) == 0:
                    continue
                if j in geometries and min(z, w) >= 2:
                    continue
                for k in a.keys() & b.keys():
                    if a[k] + b[k] >= 8 * h:
                        assert (
                            j in geometries
                            and x == y
                            and e == 1
                            and f == g == 0
                            and x in (2, 3)
                        )
                        left.add((j, x, k, a[k], b[k]))
    return left


def digit():
    low, high = F(333, 106), F(355, 113)
    log = F(694, 1000)
    assert sum(log**i / factorial(i) for i in range(6)) > 2
    assert high**2 < 12
    assert F(708, 1000) ** 2 >= F(1, 2)
    for j in range(8):
        h = 16 ** (7 - j)
        m = 2 + 2 / low * (1 + (4 * (7 - j) - 1) * log) + high / 12 if h > 1 else 1
        r = 2 / low * (2 + (4 * j - 1) * log) + high / 12 if j else 0
        b2 = (1 + 15 * high / (8 * h)) / 16
        u = 1 + (F(708, 1000) + high / (32 * h)) * r
        assert (16 * eta * m * u) ** 2 * b2 < 211**2
    assert 99 < 10**2 and 221**128 < 2**998
    c = F(sum((16 - abs(i)) ** 2 for i in range(-15, 16)), 16**4)
    assert (q * eta**4 * c**8) ** 256 < F(1, 2**1192)
    assert (eta / 16**4 + F(99, q)) ** 2 < F(1, 2**23)
    print("one plane Fourier norm below 2^998, endpoint cost below 2^-194")


def budget():
    assert quantile(1) == 10941
    affine = 0
    for h in range(1, 17):
        atom = q ** (1024 * h)
        mixed = q**128 << (8192 * (4 * h - 1))
        pure = (2 * q**64) << (4096 * (8 * h - 1))
        assert (mixed + pure) << 2000 < atom
        affine = max(affine, F(mixed + pure, atom))
    prior = F(1, 2**151) + F(1, 2**157)
    plane = prior + 24 * 8 * (
        F(4, 2**194) + F(9, 2**500) + 3 * affine + eta**128 / 2**160
    )
    halves = prior + F(1, 2**151) + 48 * 256 * eta**64 / 2**166
    assert plane < F(1, 2**150)
    assert plane + halves < F(1, 2**149)
    print("all planes with singleton cutoff 10941 plus previous halves below 2^-149")


digit()
left = remaining()
print("remaining sum profiles", len(left))
final_cases(left)
budget()
