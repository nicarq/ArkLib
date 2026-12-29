from fractions import Fraction as F
from functools import cache
from math import ceil, floor
from pathlib import Path

from certificate import (
    BMAX,
    M,
    P,
    check_pair,
    cos_range,
    exp_up,
    kernel,
    mag,
    pair_bound,
    power_up,
    sin_range,
    times,
    up,
)
from colexpair import penalty, savings
from colexratio import logupper, prices, ratio
from table import build, tilts

assert __debug__
PADS = [
    list(map(int, r.split()))
    for r in Path(__file__).with_name("morepad.txt").read_text().splitlines()
]
assert len(PADS) == 4 and all(len(r) == 64 and min(r) >= 0 for r in PADS)


@cache
def binary(v, z, e, count, low):
    B = max(v)
    if B == 0:
        return P, (F(0),) * 17, F(0)
    if not low:
        e = 5000 * round(F(e, 5000))
        B = up(B * 100, P) * (P // 100)
    pr = prices(B, e)
    a, b, c = pr
    assert 0 < c <= b <= a < 1 and B <= P
    d = 1 + 3 * (a - b) / (a * (1 + F(B, P) * b)) + (a - c) / (a * (1 + F(B, P) * c))
    L = tuple(logupper(F(h, P) * a) for h in v)
    H = max(L[i] * 256 / i**2 for i in range(1, 17))
    assert H >= max(L) and H > 0
    mu = max(0, (1 - F(exp_up(-count * d * H), P)) / (count * d * H))
    keep = savings(v, z)
    keep = tuple(min(k, j // 10) for k, j in zip(keep, v)) if e <= 110000 else (0,) * 17
    base = ratio(B, pr)
    K = power_up(base + penalty(B, a, max(keep)), count)
    N = tuple(logupper(F(h - k, P) * a) for h, k in zip(v, keep))
    m = max(u - t for u, t in zip(L, N))
    rho = (F(exp_up(7 * count * m), P) - 1) / (7 * count * m) if m else 1
    cost = min((mu * d * u - 14 * rho * (u - t)) / (128 * t) for u, t in zip(L, N) if t)
    assert all(0 <= t <= u and (u == 0 or t > 0) for u, t in zip(L, N))
    if count == 11:
        bmax = 224 * max(N[1], N[2] / 4)
        add = 224 * max(
            F(0), F(246 * v[1], 1000 * P) - N[1], (F(246 * v[2], 1000 * P) - N[2]) / 4
        )
        eps = mu * d * bmax / 128
        K = ceil(F(K * exp_up(add), P) * (1 + eps))
        cost /= 1 + eps
    assert (768 * H + 2) * cost <= 1
    return K, N, F(floor(cost * P), P)


@cache
def interp(q, idx):
    ch = [(q**a + q ** (-a)) / 2 for a in range(17)]
    sh = [(q ** (-a) - q**a) / 2 for a in range(17)]
    H = pair_bound(ch[-1] - 1)
    assert ch[-1] - 1 <= BMAX
    common = 0
    precise = []
    e = max(35000, min(145000, round(17500000 / max(1, (1 - q) * 10000 - 52))))
    pads = PADS[idx + 2 * (e > 73000)]
    for j in range(M // 2 + 1):
        k = kernel(j, q, pads) * (1 if j in (0, M // 2) else 2)
        z = []
        for a in range(17):
            x = times(cos_range(j * a), ch[a])
            y = times(sin_range(j * a), sh[a])
            z.append((x, y, mag(x, y)))
        if check_pair(z):
            common += k * H
            continue
        v = tuple(max(0, v - P) for x, y, v in z)
        rec = []
        for count in (11, 12):
            kc, U, c = binary(v, tuple(z), e, count, j < 40)
            rec.append((k * kc, U, c))
        precise.append(tuple(rec))
    return common, precise


@cache
def tail(E, s, idx):
    q = F(10000 - s, 10000)
    assert 0 < q < 1 and 0 < E <= 172032
    common, precise = interp(q, idx)
    scale = F(65536, M) * q ** (496 + 33 * idx) / P**2 * 10**9
    out = []
    for count in (11, 12):
        for a in range(1, 17):
            total = common
            for pair in precise:
                w, U, c = pair[count - 11]
                x = F(E, a * a) * U[a]
                assert x * c < 1
                total += ceil(F(w * exp_up(x), P) * (1 - x * c))
            out.append(ceil(total * scale))
    return out


def rows(E, s, t):
    r = 5 if s >= 315 else 0 if s > 215 else -5
    s = min(s + r, 430)
    t = min(t + r, 430)
    return tuple(a + b for a, b in zip(tail(E, s, 0), tail(E, t, 1), strict=True))


if __name__ == "__main__":
    for E in [51500, 55000, 60000, 70000, 90000, 110000, 130000]:
        row = rows(E, *tilts(E))
        print(E, max(row[:16]), max(row[16:]), flush=True)
    for n in (11, 12):
        price = build(
            lambda E, s, t, count=n: rows(E, s, t)[
                16 * (count - 11) : 16 * (count - 10)
            ]
        )
        print(n, 50 * max(i for i, v in enumerate(price) if v <= 975000000), flush=True)
        data = "".join(f"{50 * i} {v}\n" for i, v in enumerate(price))
        assert Path(__file__).with_name(f"direct{n}.txt").read_text() == data
