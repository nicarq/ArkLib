from collections import defaultdict
from math import comb

from increments import S, upper_root
from third_spectrum import ORDERS, both, count, options
from windows import OBSERVATIONS, F, Q, cache, ceil, highest, projection, spectrum


@cache
def histogram(length, h, m):
    n = 16 * length
    total = defaultdict(F)
    labels = 0
    for t in range(m + 1):
        for u in range(m + 1 - t):
            for v in range(m + 1 - t - u):
                z = t + u + v
                if not z:
                    continue
                d = m - z
                how = comb(n, t) * comb(n - t, u) * comb(n - t - u, v)
                choices = [options(h, k, j, z > j) for k, j in zip(ORDERS, (t, u, v))]
                basis = [x[0][1] for x in choices]
                mass = count(*basis, d)
                labels += how * mass
                for i, group in enumerate(choices):
                    for a, b in group[1:]:
                        vec = basis.copy()
                        vec[i] = b
                        mass = min(mass, a * count(*vec, d))
                if t and u + v:
                    mass = min(mass, count(both(h, t, v == 0), *basis[1:], d))
                total[z] += mass * how
    assert labels == sum(comb(128 * n, i) * 14**i for i in range(1, m + 1))
    assert sum(total.values()) == spectrum(length, h, m)
    return total


@cache
def norm(d, m):
    a, b = 1, 0
    for i in range(2, m + 1):
        a, b = b, 2 * (i - 1) * (d * a + b)
    return F(b)


@cache
def bound(t, d, m, v):
    n = t * 128
    p = m // 2
    if v == 0:
        return upper_root(norm(n // 4, m))
    local = ceil(n * F(21, 52))
    a = upper_root(norm(local, m), m)
    b = upper_root(norm(d, m), m)
    e = upper_root(norm(n // 2, m), m)
    y = F()
    for i in range(min(v, p) + 1):
        if i == 1:
            continue
        for f in range(0, i + 1, 2):
            if 2 * i - f > v:
                continue
            if i == f == 2 and v < 4:
                y += comb(p, 2) * a ** (p - 1)
            else:
                y += comb(p, i) * comb(i, f) * a ** (p - i) * b ** (i - f) * e**f
    return y


@cache
def improved(b, k, l, h, j, tau=3, limit=6):
    w = 1024 * tau // k + OBSERVATIONS[b]
    s, c, A, B = projection((l, h, j), w, k, F(1), 84, 1, F(13, 21))
    N = l * 2048
    d = ceil(c - F(13 * c * c, 21 * N))
    m = 4 * j
    rho = F(2**32, Q) ** 2048
    parts = []
    for v in range(limit):
        rates = histogram(l, h, m - v)
        inner = F()
        for t, x in rates.items():
            coef = min(F(1), comb(16 * l, t) * bound(t, d, m, v) ** 2 / norm(d, m))
            inner += upper_root(x * rho * coef * (highest() ** m if v == 0 else 1))
        parts.append(inner)
    parts.append(upper_root(sum(histogram(l, h, m - limit).values()) * rho))
    total = sum(parts)
    y = A + B * total
    print(
        "bias",
        b,
        k,
        l,
        h,
        j,
        w,
        s,
        c,
        "bins in ppb",
        *(ceil(x * S) for x in parts),
        "charge in 2^-80",
        ceil(y * 2**80),
        flush=True,
    )
    return y
