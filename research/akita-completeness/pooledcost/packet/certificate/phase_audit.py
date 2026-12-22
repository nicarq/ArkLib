from fractions import Fraction as Q
from functools import cache
from itertools import chain
from math import ceil, isqrt

from audit import K
from phasegrid import (
    QQ,
    SS,
    D,
    P,
    bins,
    direct,
    exponent,
    lower_shape,
    upper_shape,
    weights,
)
from quarter import C, R, exp_minus, up

assert __debug__


def root(x):
    return isqrt(x - 1) + 1 if x > 0 else 0


def fee(x):
    return max(
        0,
        max(
            sum((1 if (s + t) % 4 == 0 else 2) * v for s, v in enumerate(x))
            for t in range(4)
        ),
    )


@cache
def params(k):
    top = []
    for p in SS:
        a, b, c, d, e = (exponent(k, t, True) for t in p)
        top.append((a, [b, c, d, d, d, e, 0], upper_shape(p)))
    bot = []
    for r in QQ:
        b = exponent(k, r, False)
        for p in [500, 600]:
            h, j = lower_shape(r, p)
            m = max(
                [Q(0)]
                + [
                    (Q(R - C[i] + 1, 2 * R) - Q(p, 1000)) / (i * i)
                    for i in range(1, k + 1)
                ]
            )
            bot.append((b, h, ceil(j * m * R / 112)))
    return top, bot, direct(k)


def power(n, upper):
    if n > 40 * D:
        return int(upper)
    assert 0 <= n < 2**32
    v = R
    for s in range(0, 32, 8):
        a = n & (255 << s)
        w = v * exp_minus(a, D)[upper]
        v = up(w, R) if upper else w // R
    return v


def profile(k, g, z, u, v, r, s):
    top, bot, t0 = params(k)
    ef = [Q(g * 1000 + 2 * x * z, 1000) for x in (r, s)]
    a = max(0, (u * min(ef)) // 1)
    b = ceil(v * max(ef))
    q = min(k, root(up(min(b, 14336 * g + 16384 * abs(z)), 126)))
    err = 30 * exp_minus(383 * 126 * (R + C[q] - 1), 2000 * R)[1]
    high = R
    if a:
        w = 0
        if (r * g + 1000 * z) * (s * g + 1000 * z) > 0 and min(ef) > 0:
            w = min(
                [707107]
                + [
                    int(P * abs(Q(g * x + 1000 * z, 1000 * g + 2 * z * x)))
                    for x in (r, s)
                ]
            )
        rho = up(P + root(max(0, P**2 - 2 * w**2)), 2)
        span = min(rho, max(P // 16, up(210 * k * k * P, a)))
        for t, y, alpha in top:
            H = power(a * t, True)
            if H + err >= high:
                continue
            d = [t - j for j in y]
            f = [power(int(a * (t - Q(j * span, P))), True) - H for j in d]
            offer = H + up(P * fee(f), 224 * span)
            e = Q(span, P)
            loss = 0
            for dy in reversed(d):
                amount = min(e, Q(30 * k * k, a))
                loss += amount * dy
                e -= amount
            mx = ceil(P * loss)
            if mx:
                end = power(int(a * (t - Q(mx, P))), True)
                fraction = min(1, Q(P * fee(d), 224 * mx))
                offer = min(offer, H + ceil(fraction * max(0, end - H)))
            high = min(high, up((P - alpha) * offer + alpha * R, P) + err)
    low = max(-high, 0 if k <= 64 else -R)
    if t0:
        low = max(low, power(t0 * b, False))
    for t, alpha, beta in bot:
        low = max(
            low, ((P + alpha) * power(t * b, False) - alpha * R - beta * b) // P - err
        )
    assert -R <= low <= high <= R
    return high, low


def check(path):
    features = sorted({f for k in K for f in weights(k)})
    groups = {k: weights(k) for k in K}
    allbins = list(bins(2))
    with open(path) as z:
        n, m = map(int, z.readline().split())
        assert n == len(K) and m == len(allbins)
        assert list(map(int, z.readline().split())) == list(chain.from_iterable(K))
        assert list(map(int, z.readline().split())) == C
        aud = 0
        for j, ((u, v, r, s, h), text) in enumerate(zip(allbins, z, strict=True)):
            i, l, a, b, *x = map(int, text.split())
            assert [i, l, a, b] == [u, v, r, s]
            assert x[:32] == [up(t, 224) for t in h] and len(x) == 32 + 2 * n
            if j % 3583 != 0 and j != m - 1:
                continue
            img = {k: profile(*k, u, v, r, s) for k in features}
            for q, k in enumerate(K):
                Z = [sum(v * img[f][w] for f, v in groups[k].items()) for w in (0, 1)]
                assert [up(Z[0] * P, 384 * R), Z[1] * P // (384 * R)] == x[
                    32 + 2 * q : 34 + 2 * q
                ]
            aud += 1
    print(
        "verified grid intervals",
        len(allbins),
        "sampled feature prices",
        aud * len(features),
        "sampled symmetric prices",
        aud * n,
    )


if __name__ == "__main__":
    check("phase-128-2.txt")
