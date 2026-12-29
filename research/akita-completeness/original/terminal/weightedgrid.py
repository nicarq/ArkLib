from functools import cache

from signgrid import F, X, base, budget, masses, periodic

assert __debug__


def weights(k, pairs):
    if not k:
        z = 1
        for a, b in pairs:
            z *= a
        return z
    if len(pairs) == 1:
        return sum(pairs[0])
    h = len(pairs) // 2
    if k <= h:
        return weights(
            k, [(a * c, b * d) for (a, b), (c, d) in zip(pairs[:h], pairs[h:])]
        )
    return weights(
        k - h,
        [
            (a * c + b * d, a * d + b * c)
            for (a, b), (c, d) in zip(pairs[:h], pairs[h:])
        ],
    )


@cache
def totals(step):
    single = masses(step, 1)
    double = masses(step, 2)
    assert all(u <= x and v <= y for (u, v), (x, y) in zip(single, double, strict=True))
    cost = F(0)
    sets = [0] * 129
    for i, ((x, y), (u, v)) in enumerate(zip(single, double)):
        one = 32 * y * x**31 * u**96 + 96 * v * x**32 * u**95
        if i == 4:
            assert x == u == X
            cost += F((x + y) ** 32 * (u + v) ** 96 - X**128 - one, X**128) + F(
                one, X**128
            ) * F(33, 1000)
            continue
        if i == 3:
            cost += F(one, X**128) * F(181, 1000) ** 31 + F(
                (x + y) ** 32 * (u + v) ** 96 - x**32 * u**96 - one, X**128
            ) * F(181, 1000)
            continue
        opp = 16 * y * y * x**30 * u**96 + 48 * v * v * x**32 * u**94
        cost += F(one, X**128) * base**31 + periodic(u, v, 1) * F(
            3 * v * v + y * y, 4 * v * v
        )
        pairs = [(x, y), (u, v), (u, v), (u, v)] * 32
        prev = x**32 * u**96
        for k in range(1, 129):
            w = weights(k, pairs)
            val = w - prev - one * (k == 128) - opp * (k == 64)
            assert val >= 0
            sets[k] += val
            prev = w
        assert prev == (x + y) ** 32 * (u + v) ** 96
    return cost, sets


@cache
def charge(step, r):
    c, w = totals(step)
    return 512 * (c + sum(v * budget(k, 1, r) for k, v in enumerate(w) if v) / X**128)


if __name__ == "__main__":
    for s in [80, 102, 136]:
        print(s, *[float(charge(s, r)) for r in [30, 34, 36, 38, 40]], flush=True)
