from math import prod

from hinge import (
    J2,
    F,
    abs_sum,
    cache,
    ceil,
    coeff,
    density,
    dotpoly,
    earlier,
    eps,
    eta,
    ev,
    exact,
    expectation,
    factor,
    grid,
    group,
    h,
    mag,
    mass,
    multiply,
    polypowers,
    rank_bound,
    responses,
    slots,
    weights,
    whole_density,
    windows,
)


def poly(roots):
    P = [F(1)]
    for r in roots:
        P = multiply(P, [-F(r, 1000), 1])
    return tuple(P)


def scale(P, s):
    for n in range(2, len(P)):
        assert (
            sum(
                c * prod(range(i - n + 1, i + 1)) * s ** (i - n)
                for i, c in enumerate(P)
                if i >= n
            )
            >= 0
        )
    mn = lambda z: sum(i * c * z ** (i - 1) for i, c in enumerate(P) if i)

    def support(z):
        m = mn(z)
        d = ev(P, z) - m * (z - s)
        return 4 * m * d if m > 0 and d > 0 else 0

    gain = max(support(s * F(z, 100)) for z in (100, 105, 110, 115, 120, 125))
    assert gain > 0
    return tuple(a / gain for a in multiply(P, P))


known_set = [
    (-160, -45, 50, 175),
    (-140, -45, 60, 195),
    (-145, -45, 50, 150),
    (-125, -20, 95),
    (-80, 80),
]
res_set = [(-125, -5, 135), (-110, 10, 150), (-115, 5, 120), (-70, 70), (-95, 25, 165)]


@cache
def sigma(w, i):
    a, b, k = coeff(i)
    scale = h / (1000 * w * factor)
    fs = list(polypowers(b, 6))
    gridref = tuple(scale**j * dotpoly(exact, x) for j, x in enumerate(fs))
    linked = tuple(scale**j * dotpoly(mass, x, True) for j, x in enumerate(fs))
    g = 8 * k * scale * sum(t * exact[((j,) if j else ())] for j, t in enumerate(J2))
    link = 8 * k * scale * abs_sum(J2, mass)
    full = k * scale * mag(J2)
    zero = scale * 8 * abs(ev(a, F(-4816, 400)))
    return gridref, linked, g, link, full, zero, scale * mag(b)


@cache
def residual(w, i, polys, window):
    ref, linked, g, link, full, zero, norm = sigma(w, i)
    terms = []
    for P in polys:
        q = tuple(map(abs, P))
        cost = (
            earlier
            * density
            * w
            * factor
            * (expectation(ref, P) + g + zero * F(1, 16**6))
        )
        r = factor * (expectation(linked, q) + link)
        f = factor * (ev(q, norm) + full + zero * 2200**6)
        if not window:
            cost += earlier * w * (2 * eta * r + eps * f)
        terms.append((cost, 10 * earlier * w * f, f, 2 * r))
    return min(terms)


def bound(s):
    choices = tuple(scale(poly(rt), s) for rt in known_set)
    choices2 = tuple(scale(poly(rt), s) for rt in res_set)
    v = sum(
        weights[k]
        * factor
        * earlier
        * whole_density
        * max(
            min(expectation(group(k[1], weights[k], x), P) for P in choices)
            for x in slots[k]
        )
        for k in grid
    )
    base = norm = full = restricted = 0
    for k in windows:
        options = [residual(weights[k], i, choices2, True) for (i,) in slots[k]]
        base += max(x[0] for x in options)
        norm += max(x[1] for x in options)
        full = max(full, max(x[2] for x in options))
        restricted = max(restricted, max(x[3] for x in options))
    r = sum(
        rank_bound(
            b,
            [
                max(residual(weights[k], i, choices2, False)[0] for (i,) in slots[k])
                for k in keys
            ],
        )
        for b, keys in responses.items()
    )
    ratio = max(F(1), norm / 30537415881180805870269, full / 2**75, restricted / 48)
    assert 0 <= min(v, base, r)
    error = F(140, 10**9) * ratio + F(1, 2**190) + F(1, 2**76)
    return v, base, r, error, ratio


def report():
    values = {}
    for j in range(20, 96, 5):
        s = F(j, 100)
        grid, win, res, fee, ratio = bound(s)
        values[s] = grid + win + res, fee
        print(
            "s",
            s,
            "grid window response error in trillionths",
            *[ceil(x * 10**12) for x in (grid, win, res, fee)],
            "ratio milli",
            ceil(ratio * 1000),
        )
    for j in (25, 30, 35, 40, 45, 50, 55, 60, 65, 70, 75, 80, 90, 99):
        t = F(j, 100)
        best = min(
            (v / (t - s - 64 * h) + e / (t - s - 64 * h), s)
            for s, (v, e) in values.items()
            if s < t
        )
        print(
            "target", t, "best shift", best[1], "probability ppb", ceil(best[0] * 10**9)
        )

    k = F(200, 199) * 512 * 10**9 * h * F(5, 3)
    ppb = 10**9
    for cap in (False, True):
        print("unit cap" if cap else "original D")
        for image, upper in [
            (0, 0),
            (0, 2500),
            (0, 5000),
            (0, 10000),
            (50000, 0),
            (50000, 2500),
            (50000, 5000),
        ]:
            limits = []
            for b in (F(0), F(1, 20), F(1, 10), F(1, 5)):
                trials = [(F(132492 - image) / (5 * k * earlier), F(4, 5), F(0))]
                for s, (price, err) in values.items():
                    t = s + b
                    if t > F(4, 5):
                        continue
                    c = 1 / (1 - t)
                    transfer = c if cap else 5 * k * c
                    penalty = (price + err + 64 * h) * ppb * transfer
                    val = (
                        (132492 - image - penalty) / (k * earlier) - (5 - c) * upper
                    ) / c
                    assert (
                        k * earlier * (c * (val // 1) + (5 - c) * upper)
                        + penalty
                        + image
                        <= 132492
                    )
                    trials.append((val, t, penalty))
                val, t, penalty = max(trials)
                limits.append((val // 1, int(100 * t), ceil(penalty)))
            print(
                "image",
                image,
                "upper",
                upper,
                "limits, threshold percent, fee ppb",
                limits,
            )


if __name__ == "__main__":
    report()
