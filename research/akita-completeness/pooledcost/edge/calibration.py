from fractions import Fraction as F
from math import comb, isqrt

from colex import LAYERS, SIZE

BASIS = [1] + [0] * 31
ZERO = [0] * 32
POWERS = [(p, q) for p in range(7) for q in range(7) if (p + q) % 2 == 0]
MIXED = [(p, q, r) for p, q in POWERS for r in range(7 - max(p, q))]


def shift_add(acc, v, h, scalar):
    sgn, k = divmod(h, 32)
    w = scalar * (-1 if sgn % 2 else 1)
    for i, z in enumerate(v):
        if i + k < 32:
            acc[i + k] += z * w
        else:
            acc[i + k - 32] -= z * w


def add_site(prev, index, target=None):
    out = {}
    for p, q in POWERS:
        result = target[p, q][:] if target is not None else ZERO[:]
        for a, b in POWERS:
            if a <= p and b <= q:
                shift_add(
                    result, prev[p - a, q - b], index * (a - b), comb(p, a) * comb(q, b)
                )
        out[p, q] = result
    return out


def one():
    dp = [{(p, q): BASIS if p + q == 0 else ZERO for p, q in POWERS}]
    result = {k: ZERO[:] for k in MIXED}
    for n, k, fixed in reversed(LAYERS):
        v = (n + 3) // 4
        while len(dp) <= v:
            j = len(dp) - 1
            dp = [dp[0]] + [
                add_site(dp[l - 1], j, dp[l] if l <= j else None)
                for l in range(1, j + 2)
            ]
        active = [i // 4 for i in fixed if i % 4 == 0]
        for count in range(min(k, v) + 1):
            inactive = comb(n - v, k - count)
            if not inactive:
                continue
            term = dp[count]
            for i in active:
                term = add_site(term, i)
            for p, q, r in MIXED:
                shift_add(
                    result[p, q, r],
                    term[p, q],
                    0,
                    inactive * (count + len(active)) ** r,
                )
    assert result[0, 0, 0] == [SIZE] + ZERO[1:]
    return result


def join(x, y):
    result = {}
    for p, q, r in MIXED:
        row = ZERO[:]
        for a, b, c in MIXED:
            if a <= p and b <= q and c <= r:
                factor = comb(p, a) * comb(q, b) * comb(r, c)
                for i, coef in enumerate(x[a, b, c]):
                    if coef:
                        shift_add(row, y[p - a, q - b, r - c], i, factor * coef)
        result[p, q, r] = row
    return result


def half_angle_bounds():
    den = 10**35
    lo = hi = F(0)
    for _ in range(4):
        lo = F(isqrt(int(den**2 * (1 + lo) / 2)), den)
        hi = F(isqrt(int(den**2 * (1 + hi) / 2)) + 1, den)
    lows, highs = [F(1), lo], [F(1), hi]
    for i in range(2, 17):
        lows.append(2 * lo * lows[-1] - highs[-2])
        highs.append(2 * hi * highs[-1] - lows[i - 2])
        assert lows[-2] > 0
    assert lows[16] <= 0 <= highs[16]
    return lows[:16], highs[:16]


def evaluate(m):
    lo, hi = half_angle_bounds()
    for k in (2, 4, 6):
        coeff = ZERO[:]
        for j in range(k + 1):
            shift_add(coeff, m[j, j, k - j], 0, comb(k, j) * (-1) ** (k - j))
        assert all(coeff[i] == -coeff[32 - i] for i in range(1, 32))
        low = coeff[0] + 2 * sum(
            min(lo[i] * coeff[i], hi[i] * coeff[i]) for i in range(1, 16)
        )
        high = coeff[0] + 2 * sum(
            max(lo[i] * coeff[i], hi[i] * coeff[i]) for i in range(1, 16)
        )
        den = F(SIZE**30 * 229920 ** (k // 2), 2**k)
        print(
            "invariant array norm ratio",
            k,
            float(low / den) ** (1 / k),
            float(high / den) ** (1 / k),
        )
        if k == 6:
            assert low / den > F("2.47847907") ** 6
            assert high / den < F("2.47847908") ** 6
            assert F("2.48456") < F("2.47847907") * F("1.0025")


if __name__ == "__main__":
    oneblock = one()
    p2 = join(oneblock, oneblock)
    p3 = join(p2, oneblock)
    p5 = join(p3, p2)
    p10 = join(p5, p5)
    p30 = join(join(p10, p10), p10)
    assert p30[0, 0, 0] == [SIZE**30] + ZERO[1:]
    evaluate(p30)
