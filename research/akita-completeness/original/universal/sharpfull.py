import earlytrace as early
import schurtrace as schur
from certificate import CYL
from cohort import (
    B,
    G,
    N,
    P,
    Q,
    S,
    a,
    abs_hat,
    amp,
    c,
    cache,
    ceil,
    comb,
    exp_up,
    isqrt,
    low,
    power_up,
    up,
    verify,
)

assert __debug__


@cache
def overlap(d, unsigned=False):
    A = {}
    for n, k, F, _ in CYL:
        for m, l, H, g in CYL:
            if m > n:
                continue
            c = len(set(H) & set(F))
            t = l + sum(i < n for i in H)
            for extra in range(min(k, t) + 1):
                j = c + extra
                x = comb(t, extra) * comb(n - t, k - extra) * g * (1 + (n > m))
                if x:
                    A[j] = A.get(j, 0) + x
    assert sum(A.values()) == 1 << 196
    D = {}
    for j, f in A.items():
        for l in range(j + 1):
            k = 62 - 2 * j + (0 if unsigned else 4 * l)
            D[k] = D.get(k, 0) + f * comb(j, l) * 2 ** (31 - j)
    Y = {0: 1}
    for _ in range(d):
        z = {}
        for x, v in D.items():
            for y, w in Y.items():
                z[x + y] = z.get(x + y, 0) + v * w
        Y = z

    def q(j):
        p = 0
        for k, w in sorted(Y.items()):
            p += w
            if (p << j) * 16 >= ((1 if unsigned else 14) << (227 * d)):
                return k
        raise ArithmeticError

    return [q(j) for j in range(N + 1)]


@cache
def upper(d):
    Z = [128 * d] * (N + 1)
    p = Q(246, 1000)
    for i in range(1, 41):
        t = Q(i, 40)
        r = (
            Q(1)
            + 2 * p * (1 - p) * (Q(exp_up(t), P) - 1)
            + p * p * (Q(exp_up(4 * t), P) - 1) / 2
        )
        m = r ** (32 * d)
        x = 1
        for j in range(1, N + 1):
            while (
                x <= 128 * d and m * Q(exp_up(-t * x / 8), P) ** 8 * (1 << (j + 10)) > 1
            ):
                x += 1
            Z[j] = min(Z[j], x)
    return Z


def chord(x, t):
    if not x:
        return S
    y = max(t, up(x, 4))
    r = x
    z = 0
    for _ in range(4):
        k = min(r, y)
        z += G(2 * x - k)
        r -= k
    assert not r
    return up(z, 4)


def first(d, j):
    x = overlap(d)[j]
    y = overlap(d, True)[j]
    t = upper(d)[j]
    u = amp[1] * chord(x, t)
    for h in range(2, 8):
        u += amp[h] * up(G(min(h * h, 12) * x) + 3 * G(2 * min(h * h, 12) * x), 4)
    u += amp[8] * up(S * power_up(64 * P // 100, y), P)
    return u


def diag(d, j):
    x = overlap(d)[j]
    y = overlap(d, True)[j]
    return (
        2 * S
        + 4 * sum(G(min(h * h, 12) * x) for h in range(1, 8))
        + 256 * up(S * power_up(64 * P // 100, y), P)
    )


@cache
def J(k, L):
    z = Q(20 if k <= 10 else 25, 100)
    g = [1 + 2 * z * z, 4 * z, 2 * z * z]
    K = Q(power_up(64 * P // 100, k), P)
    A = [
        [ceil(c.D * v * (K if {i, j} == {0, 1} else 1)) for j in range(3)]
        for i, v in enumerate(g)
    ]
    for _ in range(L.bit_length() - 1):
        A = c.mul(A)
    tr = Q(sum(A[i][i] for i in range(3)), c.D)
    return min(1, tr ** (128 // L) / (z**62 * 2**258))


@cache
def high2(d):
    z = [c.s[64], c.s[32] + c.s[96], sum(c.s) - c.s[0] - c.s[64] - c.s[32] - c.s[96]]
    v = [S] * 901
    for k in a.K:
        x = up(sum(w * a.root(J(k, L) ** d, k) for w, L in zip(z, (2, 4, 8))), sum(c.s))
        for i in range(901):
            if x >= S:
                break
            v[i] = min(v[i], x)
            x = up(a.power(k) * x, S)
    return v


def q(d, h):
    return a.seq((2,) * d, h)


@cache
def meanprofile(d):
    q0 = c.s[0]
    W = sum(c.s)
    g = [None] + [q(d, h) for h in range(1, 8)] + [high2(d)]
    Y = []
    for j in range(N + 1):
        v = 0
        for h in range(1, 8):
            v += amp[h] * min(S, 1 + isqrt(up(S * (q0 * S + W * g[h][j]), W)))
        hq = up(8 * 10**6 * diag(d, min(N, j + 1)), amp[8] ** 2)
        v += amp[8] * min(S, 1 + isqrt(up(S * (q0 * hq + W * g[8][j + 1]), W)))
        Y.append((up(first(d, j), B), up(v, B) if j < N else S))
    return Y


def parity(t):
    def part(w):
        return up(
            sum(exp_up(t * w * ((k - 8) ** 2 - Q(43, 2))) for k in range(1, 16, 2)), 8
        )

    odd = up(power_up(part(1), 32) * power_up(part(2), 96), P)
    return up(low(2, t) + odd, 2)


def sharper(r, t):
    return low(r, t) if r != 2 else parity(t)


@cache
def revised(t, d, n, p):
    assert (p * n).denominator == 1
    b = int(p * n)
    u = t / (1 - p) * 224 * B / 1000
    x = exp_up(u) - P - P * u
    D = [power_up(sharper(r, t / p), b) for r in (2, 4, 8, 16)]
    assert D == sorted(D)
    C = power_up(exp_up(u), n - b) * D[-1]
    for j, (x1, y) in enumerate(meanprofile(d)):
        if not j:
            continue
        r = sum(j > k * d for k in (29, 118, 129))
        z = P + ceil(P * u * x1 / S + x * (Q(y, S) ** 2))
        C += D[r] * power_up(z, n - b) * (1 << (N - j))
    v = Q(C, (P**2) << N)
    lo, hi = 0, 1000000
    while hi - lo > 1:
        k = (lo + hi) // 2
        if v * exp_up(Q(-k, 1000)) <= P:
            hi = k
        else:
            lo = k
    assert v * exp_up(Q(-hi, 1000)) <= P
    return hi


def check_inputs():
    verify()
    f = [2 * (((i + 8) // 16 + 8) % 16 - 8) ** 2 - 43 for i in range(256)]
    assert (
        sum(
            (abs_hat(f, i) / 2) ** 2
            for i in range(1, 256)
            if min(i % 128, 128 - i % 128) >= 8
        )
        < 8
    )
    assert sum(1 for i in range(65, 109) if i % 8 == 1) == 6
    assert [(15808 + 128 * 65 + l) // 1024 for l in (0, 127)] == [23, 23]
    assert len({n for n, k, F, _ in CYL}) == len(CYL)
    for j in range(128):
        A = [int((r + 16 * l - j) % 64 < 16) for r in range(16) for l in range(4)]
        assert all(sum(A[r : r + 4]) == 1 for r in range(0, 64, 4))


def price(t):
    p = Q(3, 32)
    r = Q(17, 20)
    u = revised(8 * t * r, 2, 128, p)
    v = revised(8 * t / r, 3, 128, p)
    x = revised(8 * t, 3, 128, p)
    y = revised(16 * t, 3, 64, p)
    a = Q(4 * (u + v) + 6 * x + 2 * y, 16000) + Q(11, 1000)
    print("W", t, u, v, x, y, float(a), flush=True)
    return a


def fullprice(E, jobs):
    total = 0
    end = 0
    s = schur.s
    for l, r, X, Y in jobs:
        assert l == end
        end = r
        w, h = Q(X, 100), Q(Y, 100)
        t = 1 - w - h
        assert t > 0
        fixed = s * (1024 * 9632 + 4816 * (1888 + 240) + 224 * 192 + 56 * 512) - Q(
            96 * 109, 100
        )
        n = (
            Q(1, 100)
            + fixed
            + w * price(s / w)
            + t * schur.images(s / t)
            + schur.opening(s)
        )
        v = schur.combined(E, l, r, w, h)
        total += early.ex(n + v)
        print("bin", l, r, X, Y, float(n), float(v), float(n + v), flush=True)
    assert end == 100
    return early.logup(total)


if __name__ == "__main__":
    check_inputs()
    g = early.grid()
    E = tuple(early.bounds(g, k)[0] * 10**6 for k in range(1, 101))
    result = fullprice(E, [(0, 20, 62, 28), (20, 100, 58, 38)])
    print("all", float(result), flush=True)
    assert result <= Q("13.37")
