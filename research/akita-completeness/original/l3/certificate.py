from fractions import Fraction as F
from functools import cache
from math import ceil, comb, floor, isqrt
from pathlib import Path

P = 10**24
M = 1024
MASS = 1 << 98
PROB = F(31, 126)
DROP = F(23, 1000)
W126 = F(135, 1000)
D = 2 * PROB + 3 * DROP - W126
BMAX = F(26, 100)
R = F(93, 115)
L = 460
assert R * L == 372
PAD = [
    list(map(int, row.split()))
    for row in Path(__file__).with_name("pad.txt").read_text().splitlines()
]
assert len(PAD) == 2 and all(len(row) == 48 and min(row) >= 0 for row in PAD)


def up(x, y):
    return -(-x // y)


def power_up(x, n):
    r = P
    while n:
        if n % 2:
            r = up(r * x, P)
        x = up(x * x, P)
        n //= 2
    return r


def exp_up(x):
    n = 1 << 24
    assert x < n
    return power_up(ceil(P / (1 - x / n)), n)


def cylinders():
    n, k, left = 128, 31, MASS
    fixed = []
    while left:
        j = max(i for i in range(k, n + 1) if comb(i, k) <= left)
        count = comb(j, k)
        yield j, k, tuple(fixed), count
        left -= count
        n, k = j, k - 1
        fixed.append(n)


CYL = tuple(cylinders())
assert len(CYL) == 30 and sum(c for _, _, _, c in CYL) == MASS


def cylinder_bound():
    target = [PROB] * 123 + [PROB - DROP] * 3 + [W126, 0]
    bounds = [0] * 64
    for n, k, f, c in CYL:
        assert len(f) == 31 - k and n + len(f) <= 128 and 127 not in f
        if R * (k - 1) < (1 - R) * (1 + BMAX) * (n - k):
            for j in range(64):
                bounds[j] += c * ceil(P * (1 + BMAX) ** 31)
            continue
        diff = [(F(k, n) if i < n else int(i in f)) - t for i, t in enumerate(target)]
        assert diff[127] == 0
        for mask in range(64):
            d = sum(max(x, 0) for x in diff[:121]) + sum(
                diff[121 + j] for j in range(6) if mask >> j & 1
            )
            bounds[mask] += c * exp_up(BMAX * d)
    a = F(max(bounds), MASS * P)
    assert a <= F(100002, 100000)
    return ceil(P * a**12)


def pair_bound(bound=BMAX):
    r = F(0)
    for n, k, f, c in CYL:
        if n >= 104:
            assert 3 * (n - 2 - 2 * (k - 2)) >= 4 * (k - 1)
            r += c * (1 + bound) ** len(f) * (1 + F(128 - n, n) * bound) ** k
        else:
            r += c * (1 + bound) ** 31
    return ceil(P * (r / MASS) ** 12)


K = cylinder_bound()
H = pair_bound()


def root_up(x):
    assert x >= 0
    return isqrt(x - 1) + 1 if x else 0


@cache
def cos_range(j, n=M):
    if j < 0 or j >= n:
        return cos_range(j % n, n)
    if j == 0:
        return P, P
    if j * 2 > n:
        return cos_range(n - j, n)
    if j * 4 > n:
        l, h = cos_range(n // 2 - j, n)
        return -h, -l
    if j * 4 == n:
        return 0, 0
    l, h = cos_range(j, n // 2)
    return isqrt((P + l) * P // 2), root_up(up((P + h) * P, 2))


def sin_range(j):
    return cos_range(M // 4 - j)


def times(interval, q):
    assert q >= 0
    l, h = interval
    return floor(l * q), ceil(h * q)


def mag(x, y):
    return root_up(max(-x[0], x[1]) ** 2 + max(-y[0], y[1]) ** 2)


def kernel(j, q, pad):
    c, d = cos_range(j)
    s, t = sin_range(j)
    assert 0 <= s <= t
    den_lo = P * (1 + q * q) - 2 * q * d
    den_hi = P * (1 + q * q) - 2 * q * c
    assert 0 < den_lo <= den_hi
    xl, xh = floor(P * (P - q * d) / den_hi), ceil(P * (P - q * c) / den_lo)
    yl, yh = floor(P * q * s / den_hi), ceil(P * q * t / den_lo)
    for k, v in enumerate(pad, 1):
        a, b = cos_range(j * k)
        e, f = sin_range(j * k)
        xl += a * v // 10**6
        xh += up(b * v, 10**6)
        yl -= up(f * v, 10**6)
        yh -= e * v // 10**6
    return mag((xl, xh), (yl, yh))


def check_pair(z):
    if any(a[2] > P for a in z[:9]):
        return False
    for a in range(9, 17):
        for b in range(a % 2, 17 - a, 2):
            x, y, t = z[a]
            u, v, s = z[b]
            beta = max(
                3 * P // 2, mag((x[0] + u[0], x[1] + u[1]), (y[0] + v[0], y[1] + v[1]))
            )
            gamma = max(P, up(t * s, P))
            if beta + gamma > 3 * P:
                return False
    return True


@cache
def frequencies(q, idx, refine=False, cutoff=None):
    assert 0 < q < 1
    ch = [(q**a + q ** (-a)) / 2 for a in range(17)]
    sh = [(q ** (-a) - q**a) / 2 for a in range(17)]
    B = ceil(P * (ch[-1] - 1))
    assert 0 < B <= P * BMAX
    assert all(256 * (ch[a] - 1) <= a * a * F(B, P) for a in range(17))
    h = pair_bound(ch[-1] - 1) if refine else H
    common = 0
    terms = [{} for _ in range(17)]
    passed = 0
    pad = PAD[idx] if cutoff is None else ()
    for j in range(M // 2 + 1 if cutoff is None else cutoff):
        k = kernel(j, q, pad) * (1 if j in (0, M // 2) else 2)
        z = []
        for a in range(17):
            x = times(cos_range(j * a), ch[a])
            y = times(sin_range(j * a), sh[a])
            z.append((x, y, mag(x, y)))
        if check_pair(z):
            passed += 1
            common += k * h
            continue
        for a in range(17):
            b = min(max(0, z[a][2] - P), B * a * a // 256 + 1)
            terms[a][b] = terms[a].get(b, 0) + k
    return ceil(B * R), common, terms, passed


def column(E, idx, q, refine=False, cutoff=None):
    assert 0 < E <= 172032
    B, common, terms, _ = frequencies(q, idx, refine, cutoff)
    scale = F(65536, M) * q ** (496 if idx == 0 else 529)
    out = []
    for a in range(1, 17):
        v = 0
        for b, k in terms[a].items():
            if b == 0:
                v += k * P
                continue
            u = F(b, P)
            taylor = R * b * (1 - (1 - R) * u / 2 + (1 - R) * (2 - R) * u * u / 6)
            A = F(E, a * a) * ceil(taylor)
            assert 2 * A <= 1536 * B
            t = PROB * A
            w = A / (1536 * B)
            r = power_up(P + ceil(t / 372), L)
            l = power_up(P + ceil((t - 12 * D * B) / 372), L)
            v += k * ceil((1 - w) * r + w * l)
        out.append(ceil(scale * 10**9 * (common + up(v * K, P)) / P**2))
    return out


def price(E, q1, q2):
    p = column(E, 0, q1)
    r = column(E, 1, q2)
    return [x + y for x, y in zip(p, r)]


def main():
    print("K,H rounded up at scale", P, K, H)
    for idx, q in enumerate((F(962, 1000), F(960, 1000))):
        print("q, paired frequencies of 513", q, frequencies(q, idx)[3])
    print(
        "energy, q1 and q2 in ten-thousandths, max and all amplitude prices in billionths"
    )
    for E in (
        45000,
        48000,
        50000,
        50100,
        50650,
        51500,
        52000,
        52500,
        53000,
        53650,
        54000,
        54850,
        60000,
        80000,
    ):
        a = min(430, round(F(380 * 51500, E)))
        b = min(430, round(F(400 * 51500, E)))
        q1 = F(10000 - a, 10000)
        q2 = F(10000 - b, 10000)
        vals = price(E, q1, q2)
        print(E, 10000 - a, 10000 - b, max(vals), *vals)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    main()
