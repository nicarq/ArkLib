from fractions import Fraction as F
from functools import cache, partial

import onetrace as z
import retryfour as rr
import singleopening as so
from rareprice import D2, D, P, bc, beta, m, o, pc, root, rp, up
from shellbands import schedule

a = so.a
alpha = F(".525")
c = 1 + alpha
assert __debug__


@cache
def geometry(t, t0, k, tail, A, u, Q, V):
    _, L, C, W = bc.limits(F(0), 0, tail)
    T = t / u
    p = bc.small
    S = 2 * p * T
    s0 = (F(".525") if k == F(".205") else F(".566")) * t0
    assert t > 0 and t0 > 0 and 0 < u < 1 and Q >= 0 and V >= 0
    G = C + s0 * W / (1 - s0 * root(L / 2))
    F0 = max(1 / s0, A / F(".999"), (1 / s0 + root(2 * A * A) / F(".999")) / 2)
    f = c * A + alpha * D
    lo = A + alpha * (D + max(Q, V))
    J = A + alpha * root((D + A + max(Q, V)) ** 2 + Q**2 + 2 * V**2)
    M = c * F0 + alpha * D
    assert S * f < bc.ceiling and 1 - s0 * root(L / 2) > 0 and lo > 0

    def plane(gg):
        x = c * gg / (1 + gg / F0) + alpha * D
        assert 0 < x < M and 0 < f < M
        if S * M <= 1:
            return x / (1 - S * x)
        b = 1 / M
        z = (1 - b * f) * (1 + b * lo) / ((1 - S * f) * (1 + S * lo))
        return z * x / (1 - b * x) + (S - b) * f * lo / ((1 - S * f) * (1 + S * lo))

    gu = plane(G)
    gq = plane(G + F("1.9"))
    cl = bc.cl
    w = 2 * T * f
    peak = cl.plans[-1] ** 2
    rho = up(
        cl.limit
        * p
        * max(((w + v) / (1 + bc.large * v)) ** 2 for v in (0, peak))
        / (1 - S * f)
    )
    assert rho < F(".30")
    row = A + alpha * (F(".205") * Q + V / 3 + D)
    assert 2 * T * row <= peak
    X = (2 * T * (A + alpha * (F(".454") * Q + F(".817") * V + D2))) ** 2
    C = 12 * cl.base + cl.factor * X
    lip = cl.lipschitz**2 * (12 * w + root(12 * C)) / 246
    det = (
        p
        * (128 * cl.error(0) * C + 2 * cl.limit * (2 * T * J) ** 2 / (1 - S * f))
        / (2 * (1 - rho))
    )
    count = 12 * cl.constant + cl.linear * X + lip + det
    h = (bc.pp.lg(1 / (1 - S * f)) - S * f) * (J / f) ** 2
    return up(h + count), up(gu / u), up(gq / u)


def single(t, t0, n, g, k, B, d, tail, A, u, q, v, Y, Yq, *, Q, V):
    assert n == g == 0 and q > 0 and v >= 0
    H, gu, gq = geometry(t, t0, k, tail, A, u, Q, V)
    p = bc.small
    ku = 1 + 2 * p * t * gu
    kq = 1 + 2 * p * t * gq
    lg = bc.pp.lg
    if not Yq:
        assert 2 * p * t * v * kq < 1
        return H + bc.simple(t, q, Y, ku, g, n) + 2 * lg(1 / (1 - 2 * p * t * v * kq))
    a0 = max(0, t * q - 1 / (2 * p * ku) + 1 / F(Y))
    assert 0 <= a0 <= t * q
    lead = a0 * Y + lg(1 / (1 - (t * q - a0) * 2 * p * ku))
    costs = []
    for p1, penalty in bc.rates():
        K = 1 / p1 - 1 / p + 1 / (p * kq)
        a1 = max(0, t * v - K / 2 + 2 / Yq)
        if a1 <= t * v:
            costs.append(penalty / 2 + a1 * Yq + 2 * lg(1 / (1 - 2 * (t * v - a1) / K)))
    return H + lead + min(costs) + bc.pp.rates[-1][1] / 2


def costs(steps_used, detectors):
    out = []
    oldprice = o.prices

    def wrap(i, h, j, t, t0, g, n, tail, q, v, Y, k, B=0, d=0, Yq=0, **kwargs):
        if v > 14 and Yq == 0:
            if key == "a":
                Yq = (F("112") + F("26.47") - F("1.5") * rp.upper(x)) / F("1.96")
            else:
                assert key == "c" and x > 0
                Yq = (F(110) + F("30.86") - F("3.6") * x) / F("1.96")
        return oldprice(
            i, h, j, t, t0, g, n, tail, q * c, v * c, Y, k, B, d, Yq, **kwargs
        )

    o.prices = wrap
    i = 8
    r = 0
    h = 0
    for key, x, fn, plan, steps in [
        (
            "c",
            F(0),
            m.central,
            rp.central_steps,
            [54, 54, 48, 44, 42, 42, 40, 40, 40, 40, 40, 40],
        ),
        ("n", 7, m.negative, rp.negative_steps, [52, 42, 40]),
        (
            "a",
            rp.start,
            m.aux,
            rp.aux_steps,
            [52, 48, 44, 42, 40, 40, 40, 40, 40, 40, 40],
        ),
    ]:
        for idx, entry in enumerate(plan(r, h, i)):
            y, j0, *slopes = entry
            if key == "a":
                y = min(rp.last, y)
            if key == "c":
                slopes = a.central[r][idx][1:3]
                v = F(a.central[r][idx][3], 10)
                lam = rp.free[slopes[1]][0]
                Q, V = rp.cap(0, y), rp.crange(x, y)
            elif key == "n":
                v = F("1.2")
                lam = rp.free[slopes[1]][0]
                Q, V = (
                    max(rp.cap(0, F(0)), rp.cap(0, -F(y))),
                    F(".03822") * (F("7.733") + y) ** 2,
                )
            else:
                v = F("1.8")
                lam = F("4.8")

                def value(w, b, y=y):
                    u = rp.upper(y) / F(w)
                    return F(".03822") * (
                        (F("7.733") + F(b) * u) ** 2 + F(".75") * (F(16, 15) * u) ** 2
                    )

                Q, V = (
                    rp.cap(0, y),
                    max(rp.crange(x, y), value("5.2", "1.6"), value("3.2", ".6")),
                )
            assert key != "a" or rp.upper(y) <= F("3.2") * y
            m.prices = partial(
                so.prices,
                width=y - (x or -7) if key == "c" else y,
                lam=lam,
                c=v,
                f=F("1.4") if key == "n" else 0,
            )
            bc.single = partial(single, Q=Q, V=V)

            assert x < y
            j = steps[idx]
            cost = fn(i, h, r, j0, j, x, y, *slopes)
            print(key, x, y, j0, j, m.logv(cost))
            steps_used.add((1, i, h, j))
            detectors.add((1, i, h, j0))
            assert isinstance(cost, F) and cost > 0
            out.append((j, cost * (1 + P.upper(F("-30.91")))))
            x = y
        assert x == {"c": rp.end, "n": 37, "a": rp.last}[key] and idx + 1 == len(steps)
    return out


def public(i, h, r, j, j0, x, y):
    assert r == h == 0 and i == 8
    result = so.public(i, h, 1, j, j0, x, y)
    assert result[1] == z.rate(0, j0)
    return result


def verify():
    assert beta * c >= 1 and alpha > 0 and c == 1 + alpha
    cut = 27375000
    assert (
        1024 * ((cut - 25033103) / F(".321") + F(cut, 256)) <= (288 - 30) ** 2 * 114688
    )
    rr.constants()
    out = (
        m.review()
        + sum(F(1, 2**b) for b in (149, 175, 162, 280))
        + so.exclusion()
        + F(56, 2**160)
        + rr.clips()
    )
    steps, detectors = set(), set()
    old = pc.J, o.sharpen, m.public, a.prices, m.prices, bc.peak, o.prices
    try:
        pc.J = 660
        rr.reset()
        o.sharpen = so.merged
        m.public = so.public
        a.prices = so.prices
        with o.settings():
            P.rate = 35
            for x, plan in (
                (0, rp.central_steps),
                (7, rp.negative_steps),
                (rp.start, rp.aux_steps),
            ):
                z.comparison(x, plan)
            A = rr.rare(steps, detectors)
            bc.geometry = rr.geometry
            bc.peak = lambda *_: F(0)
            bc.single.cache_clear()
            samples = rr.costs(steps, detectors)
            m.base.cache_clear()
            m.public = public
            saved = bc.single
            try:
                samples += costs(steps, detectors)
            finally:
                bc.single = saved
    finally:
        pc.J, o.sharpen, m.public, a.prices, m.prices, bc.peak, o.prices = old
        rr.reset()
    assert all(40 <= j <= 95 and i == 8 and r in (0, 1) for r, i, h, j in steps)
    count = len(steps) + sum(r == 1 for r, *_ in steps)
    print("Steps", count, "Detectors", len(detectors))
    assert max(count, len(detectors)) <= 256
    saving = so.high_energy() + (1 - rr.mu1) * (cut - 26500000)
    charge = P.upper(F(".001") + (1 - rr.alpha) * F(".05") + F(".11") * F(".02"))
    B = sum(value for j, value in samples)
    high = sum(value * P.upper(-F(9 * j, 10**7) * saving) for j, value in samples)
    weighted(A * charge, B * charge, high * charge, out)


def weighted(A, B, high, out):
    assert rr.sb.rare[:2] == (F(1, 200), rr.mu0) and rr.sb.moderate[:2] == (
        F(1, 40),
        rr.mu1,
    )
    x = F("90.50")
    y = F("47.5")
    assert all(isinstance(value, F) and value > 0 for value in (A, B, high, out))
    print("Sums", m.logv(A), m.logv(B), m.logv(high))
    assert A * P.upper(x) < 1 and B * P.upper(y) < 1
    assert A + high + out < F(1, 2**130)
    total = (high + out) * P.upper(-F(4096, 200)) + F(1, 2**149)
    lo = F(1, 200)
    for hi, mu, *_ in schedule:
        assert rr.mu1 < mu < rr.mu0 and lo < hi < F(1, 40)
        p = 95 * (rr.mu0 - mu)
        ratio = p / (p + 40 * (mu - rr.mu1))
        total += P.upper(-4096 * lo) * (A + P.upper(-x * (1 - ratio) - ratio * y))
        lo = hi
    total += P.upper(-4096 * lo) * B
    print("Rare", float((A + high + out) * 2**130), "Weighted", float(total * 2**137))
    assert total < F(1, 2**137)


if __name__ == "__main__":
    verify()
