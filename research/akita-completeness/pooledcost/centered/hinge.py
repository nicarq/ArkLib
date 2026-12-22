from fractions import Fraction as F
from functools import cache
from math import comb, isqrt

from reduction import signed
from tariffs import multiply

from reference import (
    BLOCKS,
    J2,
    abs_sum,
    ceil,
    coeff,
    convolve,
    count,
    density,
    dotpoly,
    earlier,
    eps,
    eta,
    ev,
    exact,
    h,
    mag,
    mass,
    polypowers,
    profile,
    whole_density,
)

factor = F(179, 100)
slots, weights = profile()
grid = [key for key in slots if key[1] != "res"]
windows = [key for key in slots if key[1] == "res" and 23 <= key[0] <= 28]
responses = {
    b: [key for key in slots if key[1] == "res" and key[0] == b] for b in BLOCKS
}
slopes = [F(i, 4) for i in (20, 21, 22, 23, 24, 25, 26, 28, 30, 32, 36, 40)]


def rank_bound(b, values):
    n = 5 - count(b)
    return sum(sorted(values, reverse=True)[:n])


def root(z):
    assert z > 0
    return F(1 + isqrt(z.numerator * 10**10 // z.denominator), 10**5)


def expectation(P, vec):
    return sum(a * b for a, b in zip(P, vec))


def sq(P):
    return multiply(P, P)


def square(s, vec):
    b = root(s * s - 2 * s * vec[1] + vec[2])
    return tuple(a / (4 * b) for a in sq([b - s, 1]))


def sixth(s, vec):
    z = lambda k: sum(comb(k, j) * (-s) ** (k - j) * vec[j] for j in range(k + 1))
    u, v, r = z(2), z(4), z(6)
    t = (r - u * v) / (v - u * u)
    d = root(t * t - 4 * (t * u - v))
    a, b = root((t - d) / 2), root((t + d) / 2)
    f = sq(multiply([-s - a, 1], [-s - b, 1]))
    q = sq([-s + a + b, 1])
    q[0] += a * b
    P = [v / (4 * (a + b) ** 3 * a * b) for v in multiply(f, q)]
    P[1] += 1
    P[0] -= s
    return tuple(P)


def fourth(s, vec):
    u, v, r = vec[1:4]
    off = (r - u * v) / (v - u * u)
    d0 = v - off * u
    first = (off + root(off**2 + 4 * d0)) / 2
    d0 = first * (first - off)
    z = F(4, 3) * s
    A = 2 * z - off
    D = z * z - off * z - d0 - A * (z - s)
    if A <= 0 or D <= 0:
        return None
    return tuple(v / (4 * A * D) for v in sq([-d0, -off, 1]))


@cache
def group(kind, w, selection):
    out = (1,) + (0,) * 8
    for i in selection:
        out = convolve(out, signed(kind, i))
    return tuple(x * (h / (w * factor)) ** j for j, x in enumerate(out))


@cache
def known(kind, w, selection, t):
    u = w * factor
    s = 1 - 5 / t
    gain = 1 + 3 * t / 5
    z = group(kind, w, selection)
    hq = min(expectation(P, z) for P in (square(s, z), sixth(s, z), fourth(s, z)) if P)
    val = F(1, 4) + z[1] + t / 5 * z[2] + gain * hq
    assert val >= F(1, 4)
    return u * (earlier * whole_density * val - F(1, 4))


@cache
def arrays(w, i):
    a, b, k = coeff(i)
    r = h / (1000 * w * factor)

    def moments(poly, n):
        z = list(polypowers(poly, n))
        return tuple(
            tuple(r**j * dotpoly(mu, f, absolute) for j, f in enumerate(z))
            for mu, absolute in [(exact, False), (mass, True)]
        )

    ya, ra = moments(a, 2)
    yb, rb = moments(b, 4)
    correction = r * 8 * k * sum(v * exact[(j,) if j else ()] for j, v in enumerate(J2))
    paired = r * 8 * k * abs_sum(J2, mass)
    full = k * r * mag(J2)
    return (
        ya,
        ra,
        yb,
        rb,
        correction,
        paired,
        full,
        r * mag(a),
        r * mag(b),
        r * 8 * abs(ev(a, F(-4816, 400))),
    )


@cache
def local(w, i, t):
    s = 1 - 5 / t
    g = 1 + 3 * t / 5
    ya, ra, yb, rb, ce, cr, cf, av, bv, zero = arrays(w, i)
    a = (F(1, 4), 1, t / 5)
    opts = []
    for P, corrected in [(square(s, ya), False), (fourth(s, yb), True)]:
        if not P:
            continue
        if corrected:
            direct = a
            aux = tuple(g * x for x in P)
            fee = g
        else:
            direct = tuple(x + g * y for x, y in zip(a, P))
            aux = ()
            fee = 0
        gridprice = expectation(direct, ya) + expectation(aux, yb) + fee * ce
        assert gridprice >= F(1, 4)
        direct = tuple(map(abs, direct))
        aux = tuple(map(abs, aux))
        sign = expectation(direct, ra) + expectation(aux, rb) + fee * cr
        full = ev(direct, av) + ev(aux, bv) + fee * cf
        full += t * zero * 2200**6
        correction = t * zero * F(1, 16**6)
        assert 2 * factor * sign < 48
        rate = earlier * density * (gridprice + correction) - F(1, 4)
        exactprice = rate + earlier * (2 * eta * sign + eps * full)
        opts.append(
            (
                w * factor * exactprice,
                w * factor * rate,
                w * factor * full,
                2 * factor * sign,
            )
        )
    return min(opts)


def report():
    fixed = sum(weights[k] for k in grid + windows)
    variable = sum(
        rank_bound(b, [weights[k] for k in keys]) for b, keys in responses.items()
    )
    assert len(grid) == 31 and len(windows) == 36 and factor * (fixed + variable) < 1
    assert sum(5 - count(b) for b in BLOCKS) == 22
    print("weight upper billionths", ceil(10**9 * factor * (fixed + variable)))
    error = 5 * F(140, 10**9) + 5 * F(1, 2**190)
    for t in slopes:
        v = sum(max(known(k[1], weights[k], x, t) for x in slots[k]) for k in grid)
        z = 0
        window_norm = largest = restricted = 0
        for k in windows:
            terms = [local(weights[k], i, t) for (i,) in slots[k]]
            z += max(u[1] for u in terms)
            window_norm += 10 * earlier * max(u[2] for u in terms)
            largest = max(largest, max(u[2] / weights[k] for u in terms))
            restricted = max(restricted, max(u[3] for u in terms))
        assert (
            window_norm < 30537415881180805870269
            and largest < 2**75
            and restricted <= 48
        )
        response_max = 0
        for b, keys in responses.items():
            response_max += rank_bound(
                b, [max(local(weights[k], i, t)[0] for (i,) in slots[k]) for k in keys]
            )
        total = 1 + error + v + z + response_max + t * 64 * h
        print(
            "slope",
            t,
            "terms billionths",
            *[ceil(10**9 * k) for k in (v, z, response_max)],
            "intercept",
            ceil(total * 10**9),
            "norm",
            ceil(window_norm),
            "largest",
            ceil(largest),
            "restricted millionths",
            ceil(restricted * 10**6),
        )


if __name__ == "__main__":
    report()
