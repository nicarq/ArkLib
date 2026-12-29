from functools import cache
from math import ceil

from activity import B, F, cov, ex, grid, m2, opening, phase, scores, suffix
from projectedmean import op, price
from slopeprice import raised

assert __debug__


@cache
def params(L, T):
    w = F(".90")
    A, _, C, K, _ = scores(L)
    low, _ = cov(w, L)
    z = 1024 * (ex(C / w) - 1 - C / w) * A**2 / (C * C * F("1.265"))
    r = F(ceil(1000 * K / T), 1000)
    assert K / r <= T <= 135 and 0 < r < w and z < 6
    v = 1 - r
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


def charge(L, T, n):
    r, v, raw, early, partial, response, fixed = params(L, T)
    ph = raised(n) if T == 135 else phase(n, n > 20)
    A = (n - 1) * early
    C = 2 * raw + partial
    assert r * (A + C) <= A
    tilt = (A + C) * v / 67
    opens = opening(tilt * F(".29376") / (op * 224), 67)
    rem = (9 * partial + (min(112, 2 * n) + 9) * raw) / 16
    rhs = v * (price(response, n) + grid(rem))
    return fixed + r * (F(".071") + ph) + opens + rhs


if __name__ == "__main__":
    T0 = scores(F("1.5"))[3] / F(".2")
    assert 2 * ex((F("26.16") - F("3.3") * 38) / 64) ** 64 < F(1, 2**142)
    for L, T, cap in [
        (F(3), T0, F("18.11")),
        (F("3.2"), F(135), F("22.74")),
        (F("3.3"), F(135), F("26.16")),
    ]:
        costs = [charge(L, T, n) for n in range(20, 66)]
        assert max(costs) < cap
        print(float(L), float(max(costs)), flush=True)
