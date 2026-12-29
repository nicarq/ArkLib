from functools import cache
from math import ceil

from activity import B, F, cov, ex, grid, m2, opening, scores, suffix
from projectedmean import op
from sharemean import share
from skewphase import price

assert __debug__


@cache
def params(L, T):
    w = F(".90")
    A, _, C, K, _ = scores(L)
    low, _ = cov(w, L)
    z = 1024 * (ex(C / w) - 1 - C / w) * A**2 / (C * C * F("1.265"))
    r = F(ceil(1000 * K / T), 1000)
    v = 1 - r
    assert 0 < r < w and K / r <= T <= 155 and z < 6
    t = F(".2625") * L**2 / 2
    g = F(85, 4) * 16 * 128 * B / 1024
    mean = 5 * t * m2 / (1 - w * z / 6)
    fluct = 5 * L**2 * 31 * g / (2 * (1 - w))
    raw = t / v**2
    early = t / v
    partial = t / (v * (v + r * F(43, 64)))
    response = t / (v * (v + r * F(42, 64)))
    fixed = (
        low
        + mean
        + fluct
        + F(".013")
        + v
        * (F(".05") + suffix(raw * F(13, 16)) + grid(raw * F(10, 16)) + F(".25") * raw)
    )
    return r, v, raw, early, partial, response, fixed


def cost(L, T, n):
    r, v, raw, early, partial, response, fixed = params(L, T)
    A = (n - 1) * early
    C = 2 * raw + partial
    assert r * (A + C) <= A
    opens = opening((A + C) * v * F(".29376") / (67 * op * 224), 67)
    rem = (9 * partial + (min(112, 2 * n) + 9) * raw) / 16
    return (
        fixed
        + r * (F(".071") + price(T, n))
        + opens
        + v * (share(response, n, v) + grid(rem))
    )


if __name__ == "__main__":
    assert 2 * ex((F("30.86") - F("3.6") * F("36.25")) / 64) ** 64 < F(1, 2**142)
    for L, T, cap in [
        (28, 110, "15.05"),
        (30, 110, "16.81"),
        (32, 135, "19.51"),
        (33, 135, "21.86"),
        (34, 135, "24.56"),
        (35, 155, "27.56"),
        (36, 155, "30.86"),
    ]:
        R = [cost(F(L, 10), T, n) for n in range(20, 66)]
        assert max(R) < F(cap)
        print(L, T, 20 + R.index(max(R)), float(max(R)), flush=True)
