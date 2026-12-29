from math import log

from cohort import (
    B,
    G,
    N,
    P,
    Q,
    S,
    abs_hat,
    amp,
    c,
    cache,
    ceil,
    comb,
    exp_up,
    isqrt,
    low,
    overlap,
    power_up,
    profile,
    quantile,
    up,
)
from cohort import a as harmony

assert all(
    max(abs_hat([1] * 16, j), abs_hat([1] * 16, j + 128)) <= c.G ** min(192, j * j)
    for j in range(57, 113)
)


@cache
def corr(d, m, h):
    if h > 2 or m == 0:
        return quantile(d, h)
    v = harmony.seq((2,) * d + (m,), h)
    return [min(S, isqrt(up(S * (c.s[0] * S + k * sum(c.s)), sum(c.s))) + 1) for k in v]


@cache
def shell(m, a):
    def coeff(z):
        g = {0: 1}
        for _ in range(m):
            g = {
                i: 100 * g.get(i, 0) + z * (g.get(i - 1, 0) + g.get(i + 1, 0))
                for i in range(min(g) - 1, max(g) + 2)
            }
        return sum(v * PWR(a, min(i * i, 48)) for i, v in g.items())

    candidates = []
    for z in range(15, 42):
        x = coeff(z)
        num = x**128
        den = (100 ** (97 * m) * P**128 * z ** (31 * m)) << (129 * m)
        candidates.append(Q(num, den))
    return min(candidates)


@cache
def PWR(a, e):
    return exp_up(-Q(a * e, 100))


@cache
def pair_mgf(a):
    num = 0
    for j in range(32):
        f = comb(31, j) * comb(97, 31 - j)
        for l in range(j + 1):
            num += PWR(a, 62 - 2 * j + 4 * l) * f * comb(j, l) * 2 ** (31 - j)
    return Q(num, P << 129)


@cache
def zquant(d, m):
    Z = [0] * (N + 1)
    for a in [2, 3, 5, 7, 10, 14, 19, 25, 33, 45, 60, 80, 100, 140, 200, 300]:
        M = pair_mgf(a) ** d * shell(m, a)
        xx = min(700, max(0, int((log(M.denominator) - log(M.numerator)) * 100 / a)))
        q = exp_up(Q(a, 100))
        r = M * Q(power_up(q, xx), P)
        for j in range(1, N + 1):
            while xx > 0 and (r.numerator << j) > r.denominator:
                xx -= 1
                r = M * Q(power_up(q, xx), P)
            if not xx:
                break
            Z[j] = max(Z[j], xx)
    return Z


@cache
def extra(d, m):
    if m == 0:
        return profile(d)
    if m == 2:
        return profile(d + 1)
    q = [None] + [corr(d, m, h) for h in range(1, 9)]
    v = [up(sum(amp[h] * q[h][j] for h in range(1, 9)), B) for j in range(N + 1)]
    M = []
    for x, y, t in zip(overlap(d), overlap(d, True), zquant(d, m)):
        w = amp[8] * up(S * power_up(64 * P // 100, y), P)
        for h in range(1, 8):
            z = max(min(12, h * h) * x, t)
            w += amp[h] * up(G(z) + 3 * G(2 * z), 4)
        M.append(up(w, B))
    return list(zip(M, v))


def branch(t, d, m, n):
    p = Q(3, 32)
    b = int(p * n)
    u = t / (1 - p) * 224 * B / 1000
    x = exp_up(u) - P - P * u
    D = [power_up(low(r, t / p), b) for r in (2, 4, 8, 16)]
    assert D == sorted(D)
    C = power_up(exp_up(u), n - b) * D[-1]
    for j, (x1, y) in enumerate(extra(d, m)):
        if not j:
            continue
        r = sum(j > k * d for k in (29, 118, 129))
        z = P + ceil(P * u * x1 / S + x * Q(y, S) ** 2)
        C += D[r] * power_up(z, n - b) * (1 << (N - j))
    v = Q(C, P**2 << N)
    lo, hi = 0, 10**6
    while hi - lo > 1:
        k = (lo + hi) // 2
        if v * exp_up(Q(-k, 1000)) <= P:
            hi = k
        else:
            lo = k
    assert v * exp_up(Q(-hi, 1000)) <= P
    return hi


def combo(s, m):
    R = Q(17, 20)
    return [
        branch(8 * s * R, 2, m, 128),
        branch(8 * s / R, 3, m, 128),
        branch(8 * s, 3, m, 128),
        branch(16 * s, 3, m, 64),
    ]


if __name__ == "__main__":
    for m in (0, 2, 4, 6, 8):
        if m >= 4:
            print(m, zquant(2, m)[:10], flush=True)
        for s in (6000, 7000, 8000):
            x, y, z, w = combo(Q(s, 10**9), m)
            print(m, s, x, y, z, w, (5 * (x + y) + 4 * z + 2 * w) / 16000, flush=True)
