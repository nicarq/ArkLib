from hinge import (
    F,
    arrays,
    cache,
    ceil,
    coeff,
    density,
    earlier,
    eps,
    eta,
    ev,
    exact,
    factor,
    grid,
    group,
    h,
    mass,
    rank_bound,
    responses,
    slots,
    weights,
    whole_density,
    windows,
)
from tariffs import root, spec

from reference import prices

PPB = 10**9
fee = F(140, PPB)
scale = F(1, 200)


@cache
def largest(i):
    a = coeff(i)[0]
    value = max(abs(ev(a, F(x - 4816, 400))) for x in range(14337))
    return 8 * h * value / 1000


@cache
def residual(w, i):
    ya, ra, _yb, _rb, _ce, _cr, _cf, av, _bv, zero = arrays(w, i)
    c = 1 + scale
    d = (1 + 1 / scale) * zero**2
    price = w * factor
    grid = earlier * density * price * (c * ya[2] + d * F(1, 16**6))
    pair = factor * c * ra[2]
    full = factor * (c * av**2 + d * 2200**6)
    paid = grid + earlier * w * (2 * eta * pair + eps * full)
    peak = largest(i) ** 2 / price
    return grid, pair, full, paid, peak


def energy():
    centered = 400**2 * exact[(2,)]
    assert centered == 157352
    link = 400**2 * mass[(2,)]
    single = earlier * (
        density * centered + 2 * eta * link + eps * 400**2 * max(spec) ** 2
    )
    assert single < 157421
    pay = 0
    for key in windows:
        n = F(400**2, PPB) * sum(q * q for q in spec) / weights[key]
        r = F(16, PPB) * link / weights[key]
        assert n < 2**75 and r < 48
        pay += 10 * earlier * weights[key] * n
    assert pay < 30537415881180805870269
    maxdev = (14336 - 4816) ** 2
    assert 8 * maxdev < PPB
    win = 36 * 8 * earlier * density * centered + fee * 36 * PPB
    old = earlier * whole_density * (132 + 2 * 8) * 8 * centered + F(140 * PPB, 2**76)
    all198 = old + win + 22 * 8 * single
    print("single additional live energy second", ceil(single))
    print(
        "known 140, windows 36, response 22, all 198",
        *[ceil(t) for t in (old, win, 22 * 8 * single, all198)],
    )
    print("per plane all 198", ceil(all198 / (198 * 8)))
    print("per plane windows", ceil(win / (36 * 8)))


def centered():
    wsum = sum(weights[k] for k in grid + windows) + sum(
        rank_bound(b, [weights[k] for k in sub]) for b, sub in responses.items()
    )
    assert factor * wsum < 1
    assert min(weights.values()) * factor > F(1, 200)
    assert (
        min(min(p) for p in prices) >= 0 and 80 * h * max(max(p) for p in prices) < 10
    )
    assert max(largest(i) for i in range(4)) < 1
    base = sum(
        earlier
        * whole_density
        * factor
        * weights[k]
        * max(group(k[1], weights[k], x)[2] for x in slots[k])
        for k in grid
    )
    olderr = 31 * 10**2 * 200 * (F(1, 2**76) + F(1, 2**190))
    new = sum(
        rank_bound(
            b, [max(residual(weights[k], i)[3] for (i,) in slots[k]) for k in sub]
        )
        for b, sub in responses.items()
    )
    q = norm = peak = upper = restrict = 0
    for k in windows:
        W = weights[k]
        v = [residual(W, i) for (i,) in slots[k]]
        q += max(x[0] for x in v)
        norm += 10 * earlier * W * max(x[2] for x in v)
        peak += max(x[4] for x in v)
        upper = max(upper, max(x[2] for x in v))
        restrict = max(restrict, 2 * max(x[1] for x in v))
    assert upper < 2**75 and restrict < 48 and norm < 30537415881180805870269
    print(
        "window norm, max unweighted, linked millionths",
        ceil(norm),
        ceil(upper),
        ceil(restrict * 10**6),
    )
    print(
        "known 140, windows 36, response 22 terms ppb",
        *[ceil(x * PPB) for x in (base, q, new)],
    )
    print(
        "whole failure allowance ppb",
        ceil(olderr * PPB),
        "window deterministic cap",
        ceil(peak),
    )
    for bound, tag in ((1, "clipped"), (peak, "full")):
        total = base + olderr + new + q + fee * (1 + bound)
        z = root(total) + 64 * h
        print(tag, "L2 ppb", ceil(z * PPB), "second moment ppb", ceil(z * z * PPB))
    return z


if __name__ == "__main__":
    energy()
    centered()
