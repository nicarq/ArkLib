import sys
from pathlib import Path

sys.path.extend(
    str(Path(__file__).resolve().parents[1] / z) for z in ("l3", "terminal", "rank")
)
from functools import cache

import lag as l
import resgrid as outer
from basis import distribution, logup, rr, upper
from first import major
from outerbands import fresh, tile
from scorewide import Q
from together import colors

base_ns = {
    k: (
        4 if 10 <= k < 30 else 5,
        sum(1 for r in fresh for b in range(4, 10) if tile(r, b) == k),
    )
    for k in range(64)
}
R = [k for k in range(12) if k != 6]


@cache
def law(n):
    return distribution([1] * n)


@cache
def m(n, f, s, o=0):
    return (
        sum(
            w * upper(s * f(224 // (4 if n <= 4 else 16) * (i + o)))
            for i, w in enumerate(law(n))
        )
        / 16**n
    )


def row4(f, s):
    z = max(
        m(4, f, s) ** 8,
        m(3, f, s, 64) * m(3, f, s, 1) * m(3, f, s) ** 6,
        upper(s * (f(14336) + f(224) + 6 * f(0))),
    )
    return logup(rr**4 * z)


def row16(f, s):
    return logup(24 * rr**16 * m(16, f, s) ** 8)


@cache
def pair(f, t):
    y = distribution([1, 2, 2, 2] * 2)
    return 8 * t * logup(sum(w * upper(f(16 * i) / t) for i, w in enumerate(y)) / 16**8)


DEFAULT_SLOPE = Q(2, 10**9)
DEFAULT_POWER = Q(1)


def grade(
    N,
    K,
    V,
    A,
    B,
    bad=False,
    alpha=DEFAULT_SLOPE,
    xp=DEFAULT_POWER,
    grid=None,
    mu=5984,
    tight=False,
    allowance=None,
    bases=None,
    separated=False,
    endpoint=None,
    phase=None,
    table=None,
):
    l.TIGHT = tight
    mixed = isinstance(mu, tuple)
    assert not (mixed and bad)
    if allowance is None:
        allowance = 29 if bad else 142
    slopes = alpha if isinstance(alpha, tuple) else (alpha,) * 3
    if grid is None:
        grid = list(range(1500, N, 1000)) + [N]
    assert (
        sorted(grid) == grid
        and min(grid) > 0
        and grid[-1] == N
        and xp >= 1
        and len(slopes) == 3
        and min(slopes) >= 0
    )
    if isinstance(A, int):
        A = [A] * 7
    ns = {k: (*c, A[colors[k]]) for k, c in base_ns.items()}
    outer.COSTS = outer.TABLE if table is None else table
    outer.B = l.B = B
    outer.outer.cache_clear()

    if phase:
        from phasegain import gains
        from phasegain import price as phase_price

        assert mixed and not bad and bases is not None and xp == 1
        grade_key, betas, share, step = phase
        credit = sum(gains(grade_key))
        assert min(betas) >= 0 and step > 0
        end = 2 * credit
        cuts = [*range(0, end, step), end]

    def mode(p, u):
        l.P = p
        l.J = p * B * u
        for f in (l.openbase, l.highcurve, l.middlecurve, l.rate):
            f.cache_clear()

        @cache
        def price(c, op, e, group):
            slope = slopes[group]
            beta = betas[group] if phase else 0
            error = Q(7, 80) * p * u / l.PM * (step * beta) ** 2 if phase else 0
            return error + max(
                l.rate(c, op, top, K, mu, V, e, bases, d) * Q(512, 510) / u
                - bot**2 * slope
                + (beta * (d - credit) if phase else 0)
                for top, bot in zip(grid, [0] + grid)
                for d in (cuts if phase else [0])
            )

        return lambda k, op, e: (
            price(ns[k], op, e, 0 if k < 10 else 1 if k < 30 else 2) * xp
        )

    price = mode(Q(1), Q(1))

    def curve(k):
        y = [price(k, False, i + 5 * (ns[k][0] == 4)) for i in range(288)]
        y.append(y[-1] + max(0, y[-1] - y[-2]))
        return major(y)

    outside = list(range(23)) if mixed else [*range(24), 29]
    M = {c: curve(k) for c, k in {ns[k]: k for k in outside}.items()}
    f = lambda k: M[ns[k]]
    images = 8 * sum(Q(outer.outer(c)[0], c[2]) for c in ns.values())
    raw = B * (
        Q(97495 * 512, 100000) - (sum(Q(allowance, a) for a in A) + Q(images, 10**9))
    )
    op = 8 * sum(price(k, True, 5) for k in (range(23, 30) if mixed else range(24, 29)))
    tail = 8 * sum(price(k, False, 5 * (k < 34)) for k in range(30, 32))
    price = mode(Q(10, 9), Q(1))
    tail += 8 * sum(price(k, False, 0) for k in range(41, 64)) + 7 * price(40, False, 0)
    price = mode(Q(10, 9), Q(64, 62))
    tail += 8 * sum(price(k, False, 5 * (k < 34)) for k in range(32, 40)) + price(
        40, False, 0
    )
    if endpoint is not None:
        assert bad and separated and xp == 1
        cost = endpoint(f)
    elif bad and separated:
        assert xp == 1
        held = (
            8 * sum(f(k)(14336) for k in [6, *range(12, 24), 29])
            - 114
            + sum(pair(f(k), Q(1)) for k in R)
        )
        t = Q(1, 5)
        z = Q(3, 100)
        u = (t - 2 * z) / 8
        other = (
            8 * sum(f(k)(14336) for k in [6, 14, 15, 29])
            + z * sum(row4(f(k), 1 / z) for k in [12, 13])
            + u * sum(row16(f(k), 1 / u) for k in range(16, 24))
            - (1 - t) * 114
            + sum(pair(f(k), t) for k in R)
        )
        cost = max(held, other)
    elif bad:
        t = Q(7, 100)
        cost = 8 * sum(f(k)(14336) for k in [6, *range(12, 24), 29]) - (1 - t) * 114
    else:
        w = Q(17, 100)
        z = Q(9, 100)
        u = (1 - w - 2 * z) / (9 if mixed else 11)
        t = 1 - w - (2 if mixed else 3) * u
        cost = (
            w * row16(f(6), 1 / w)
            + z * sum(row4(f(k), 1 / z) for k in [12, 13])
            + u * sum(row16(f(k), 1 / u) for k in outside if k >= 14)
        )
    cp = 0 if bad and separated else sum(pair(f(k), t) for k in R)
    if phase:
        assert 0 < share <= 1 - t and l.PM >= l.PL > 0
        cost += phase_price(grade_key, betas, share)
    out = raw - (tail + op + cost + cp) / xp
    print(
        N,
        K,
        V,
        A,
        float(B),
        bad,
        tuple(map(float, slopes)),
        float(xp),
        *(round(float(x), 4) for x in (raw, op, tail, cost, cp, out)),
        flush=True,
    )
    return out


if __name__ == "__main__":
    for N, K, V, b in [
        (7000, 600, 450, 70),
        (7000, 600, 450, 68),
        (9000, 600, 450, 66),
        (12000, 600, 450, 57),
    ]:
        grade(N, K, V, [11, 8, 15, 14, 10, 16, 13], Q(b, 100))
