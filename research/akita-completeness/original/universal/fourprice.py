import sys
from functools import cache

from adapt import Q, R, base_ns, colors, l, major, outer, pair, row4, row16
from budget8 import budget, rates
from budget8 import grades as scheduled_grades
from guard8 import changed, reserve
from openpoint import groups, phase
from pairbound import load
from phasegain import gains
from phasetable import checks, grades, schedule, six

assert __debug__


def spline(z):
    a, b, c = z[1], 0, 0
    r = {}
    for i, v in enumerate(z[1:]):
        if v > a:
            w = min(
                i,
                140
                if i < 500
                else 70
                if i < 650
                else 28
                if i < 800
                else 12
                if i < 950
                else 5
                if i < 1150
                else 2,
            )
            h = (v - a + w * w - 1) // (w * w)
            a += h * w * w
            b += 2 * h * w
            c += h
            r[i - w] = r.get(i - w, 0) + h
        a += b + c
        b += 2 * c
    y = []
    a, b, c = z[1], 0, 0
    for i, v in enumerate(z[1:]):
        assert a >= v
        y.append(a)
        c += r.get(i, 0)
        a += b + c
        b += 2 * c
    return y


@cache
def screen_values():
    cdf = l.square_cdf(1)
    return [
        -l.high((1 << 512) - cdf[j * 50 - 50], 1 << 512) if j else 0 for j in range(288)
    ]


def case(b, u, exceptional=False):
    _, a, c, _ = schedule[b]
    g = grades[b]
    h = six[b]
    outer.COSTS = load()
    outer.outer.cache_clear()
    l.B = outer.B = B = Q(u, 100)
    l.TIGHT = True
    l.J = B * Q(4, 3)
    l.P = Q(4, 3)
    l.PH = Q(14, 100)
    l.PL = Q(16, 100)
    betas = tuple(Q(x, 10**6) for x in c)
    ns = {k: (*v, a[colors[k]]) for k, v in base_ns.items()}
    credit = sum(gains(b))
    step = 450
    cuts = [*range(0, 2 * credit, step), 2 * credit]
    coefficient = 20 if exceptional else 21
    allowance = 30 if exceptional else 142

    def mode(special):
        l.PM = Q(43 if special else 70, 100)

        @cache
        def opening_curve(n, opening):
            d = l.base(n)[1]
            weight = l.PM if special else l.PH
            if opening:
                scores = screen_values()
                y = [v * 1000 for v in d]
                z = [
                    l.exp2up(
                        Q(
                            max(
                                x - t * coefficient
                                for x, t in zip(y[i : i + 288], scores, strict=True)
                            ),
                            1000 * l.UNIT,
                        )
                        * l.J
                        / weight
                    )
                    for i in range(len(d) - 287)
                ]
            else:
                z = [l.exp2up(Q(v, l.UNIT) * l.J / weight) for v in d]
            if not special:
                return z
            return [
                l.exp2up(Q(l.high(x, l.ONE), l.F) * weight / l.PH) for x in spline(z)
            ]

        l.openbase = opening_curve
        for function in (l.highcurve, l.middlecurve, l.rate):
            function.cache_clear()

        @cache
        def bill(n, op, extra, beta):
            err = Q(7, 80) * l.P / l.PM * (step * beta) ** 2
            return err + max(
                l.rate(
                    n,
                    op,
                    8200,
                    h[2],
                    (g[-1], h[-1]),
                    (g[-2], h[-2]),
                    extra,
                    checks[b],
                    d,
                )
                * Q(512, 510)
                + beta * (d - credit)
                for d in (cuts if beta else [0])
            )

        def price(i, extra):
            beta = (
                0
                if special or exceptional
                else betas[0 if i < 80 else 1 if i < 240 else 2]
            )
            opening = 192 <= i < 232 if exceptional else 184 <= i < 240
            return bill(ns[i // 8], opening, extra, beta)

        return price

    images = 8 * sum(Q(outer.outer(n)[0], n[2]) for n in ns.values())
    raw = B * (
        Q(97495 * 512, 100000) - sum(Q(allowance, x) for x in a) - Q(images, 10**9)
    )
    costs = {}
    tail = Q(0)
    for flag in (False, True):
        price = mode(flag)
        for j in range(512):
            if (j in changed or j - 1 in reserve) != flag:
                continue
            if j < 184:
                key = ns[j // 8], flag
                if key not in costs:
                    y = [price(j, v + 5 * (j >= 80)) for v in range(288)]
                    y.append(y[-1] + max(0, y[-1] - y[-2]))
                    costs[key] = major(y)
            else:
                tail += price(
                    j,
                    5 * (j < 272)
                    + 287 * (exceptional and (184 <= j < 192 or 232 <= j < 240)),
                )

    def f(k):
        return lambda x: max(
            costs[ns[k], j in changed](x) for j in range(8 * k, 8 * k + 8)
        )

    if exceptional:
        t = Q(1, 10)
        cost = 8 * sum(f(k)(14336) for k in [6, *range(12, 23)]) - (1 - t) * 115
        phase_cost = Q(0)
    else:
        w = Q(17, 100)
        z = Q(9, 100)
        v = (1 - w - 2 * z) / 9
        t = 1 - w - 2 * v
        cost = (
            w * row16(f(6), 1 / w)
            + z * sum(row4(f(k), 1 / z) for k in (12, 13))
            + v * sum(row16(f(k), 1 / v) for k in range(14, 23))
        )
        phase_cost = phase(groups(), b, tuple(Q(4, 3) * x for x in betas))
    cp = sum(
        pair(costs[ns[k], j in changed], t) / 8
        for k in R
        for j in range(8 * k, 8 * k + 8)
    )
    opening_cost = B * Q(coefficient, 1000) * (212 if exceptional else 867)
    net = raw - tail - cost - cp - phase_cost - opening_cost - Q(7, 4)
    print(
        b,
        u,
        exceptional,
        *(float(x) for x in (raw, tail, cost, cp, phase_cost, opening_cost, net)),
        flush=True,
    )
    return net


if __name__ == "__main__":
    budget()
    assert tuple(schedule) == scheduled_grades
    tilts = (68, 65, 62, 60, 55, 50, 47, 43, 40, 36, 32, 27, 26)
    choices = set(map(int, sys.argv[1:]))
    assert choices <= set(schedule) | {0}
    if not choices or 0 in choices:
        assert case(35, 39, True) >= 152
    for b, u, target in zip(schedule, tilts, rates, strict=True):
        if not choices or b in choices:
            assert case(b, u) >= target
