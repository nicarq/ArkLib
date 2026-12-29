from collections import Counter
from functools import cache

from leafplane import images, inflation
from outerplane import fresh
from roleprice import (
    C,
    F,
    J,
    P,
    aux_steps,
    cap,
    central_steps,
    free,
    grade,
    last,
    limits,
    negative_steps,
    pp,
    profiles,
    settings,
    theta,
    trace,
    upper,
)
from rowanchor import extra
from spectrumcap import op, second

assert __debug__
epsilon = F(".015")
alpha = 1 - epsilon
unit = F(224, 10**6)
mass = F(31, 128)


def diagonal():
    p = mass
    a = p / (1 - p)
    w = 128 * p * (1 - p)
    term = F(1)
    val = term
    for j in range(1, 80):
        term *= w * w / (4 * j * j)
        val += term
    assert w * w < 2 * 80**2
    f = (val + term) * pp.upper(-w)
    price = f * a ** (-31) * (1 + a) ** 128 / 2**98
    assert pp.lg(price) < F(".45")
    assert F(1, 8) + F(".63") / 512 < F(".127")
    assert F("3.6") * mass < 4 * F(".225")
    assert F("3.6") * mass > 3 * F(".2625")
    assert F("3.6") < 4 * alpha
    assert all(z >= 0 for _, z in pp.rates)
    assert F(".225") <= min(b for b, _ in pp.rates)


def geometry():
    weights = {
        (3, 1, 0): 532,
        (3, 1, 1): 622,
        (3, 1, 2): 662,
        (4, 1, 0): 604,
        (4, 1, 1): 691,
        (4, 1, 2): 738,
        (4, 2, 0): 0,
    }
    counts = Counter()
    for j in range(0, 512, 8):
        p = 2 if j in (208, 216) else 1
        n = sum(y == j for _, y in images) - int(p == 1)
        m = sum(y == j for _, y in fresh) - int(p == 1)
        counts[n, p, m] += 8
        if p == 2:
            assert (
                6 * 512 + j + 7 < 3312
                and 11 * 512 + j >= 5712
                and 11 * 512 + j + 7 < 5904
            )
    assert set(counts) == set(weights)
    assert sum(k * v for (k, _, _), v in counts.items()) == 1904
    assert sum(m * v for (_, _, m), v in counts.items()) == 512
    return [
        (k, p, m, v, F(weights[k, p, m], 1000))
        for (k, p, m), v in sorted(counts.items())
    ]


@cache
def charge(t):
    w = 2 * t * F("21.25") / 10**6

    def d(j, p):
        assert 0 <= w * p * op[j] < 1
        return 1 / (1 - w * p * op[j]) - 1

    def g(j, p):
        return (
            12152
            * F("21.25")
            * j
            * w
            * p
            * second[j]
            / (2 * 10**6 * (1 - w * p * op[j]) * mass)
        )

    delta = d(4, 1)
    assert t * (1 + delta) < theta
    cost = delta * (1090 / mass - unit * 4760 * 1904)
    for k, p, m0, N, f in geometry():
        r = f * delta
        assert 0 <= r <= delta
        trials = []
        for m in range(m0, k + 1):
            z = d(m, p)
            e = (k - m) * (4816 * r - 56 * delta + 14336 * max(0, z - r))
            if p == 2:
                e += max(0, z - delta) * (7 * 14336 + 4 * 56 + 224)
            else:
                assert z <= delta
            trials.append(unit * e + g(m, p))
        cost += N * max(trials)
    return delta, cost


def endpoints():
    for r in range(3):
        _, a, b, c = profiles[r]
        assert b > 14 * c > 0 and a - b * b / (4 * c) >= F("9.9")
        for h in (0, 1):
            for i in range(1, 9 if h else 11):
                lo = F(0)
                for hi, j, index, d in central_steps(r, h, i):
                    slope, D = trace[index]
                    u, v = free[d]
                    x = max((u - slope) * z + D - v for z in (lo, hi))
                    yield 0, r, h, i, j, x, cap(r, lo if lo else -7), 0
                    lo = hi
                lo = 7
                for hi, j, index, d in negative_steps(r, h, i):
                    slope, D = trace[index]
                    u, v = free[d]
                    for k in range(4 * lo, 4 * hi + 1):
                        z = F(k, 4)
                        x = (u - slope) * z + D - v
                        y = F(".03822") * (F("7.733") + z) ** 2
                        saving = F("3.6") * y - 3 * F(".2625") / mass * min(y, 15)
                        assert saving >= 0
                        yield 1, r, h, i, j, x, F("9.9"), saving
                    lo = hi
                for hi, j in aux_steps(r, h, i):
                    x = F(".5") * upper(min(last, hi)) + F("13.36") - F("26.47")
                    yield 2, r, h, i, j, x, cap(r, 0), 0


@cache
def budget(i, h, j):
    P.steps = P.steps[:i] + (j,) + P.steps[i + 1 :]
    grade.cache_clear()
    t, g, n = grade(i, h)
    A = limits(g, n)[0]
    base = F(".2625") * t * A - extra(t, g, n, 0)
    if not n:
        base = min(base, F(".283") * t * A - extra(t, g, n, 1))
    delta, cost = charge(t)
    return (
        t,
        base + inflation(t) - t * mass * cost - 12 * F(".45") * epsilon,
        t * delta / theta,
    )


def prove():
    diagonal()
    data = {}
    old = P.steps
    try:
        with settings():
            C.Jbound = J
            for e, r, h, i, j, x, q, saving in endpoints():
                t, price, d = budget(i, h, j)
                slack = (
                    price + t * mass * (2 * q * alpha + saving) - d * (F("7.03") + x)
                )
                limit = slack * epsilon / (F(".127") * t * t)
                key = e, r
                data[key] = min(data.get(key, 1000), limit)
    finally:
        P.steps = old
        grade.cache_clear()
    for k, v in sorted(data.items()):
        print(k, float(v))
        assert v >= 2
    assert P.upper(F("-91")) + F(1, 2**144) < 1 / P.upper(F("90.99"))
    assert P.upper(F("-76.05")) + F(1, 2**144) < 1 / P.upper(F("76.04"))
    assert (
        2 * P.upper(F("-90.99")) * 2**130 < 1 and 2 * P.upper(F("-76.04")) * 2**108 < 1
    )


if __name__ == "__main__":
    prove()
