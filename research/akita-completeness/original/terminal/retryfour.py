import sys
from fractions import Fraction as F
from functools import partial
from pathlib import Path

sys.path.extend(
    str(Path(__file__).resolve().parents[1] / s) for s in ("l3", "universal")
)
import onetrace as z
import shellbands as sb
import singleopening as so
from rareprice import P, alpha, bc, constants, m, o, pc, rp, shifted, shifted_delta
from shellbands import schedule

assert __debug__
a = so.a
cut = 27300000
mu0, mu1 = (x[0] for x in rp.profiles[:2])


def clips():
    assert cut <= 28000000 and schedule[-1][:2] == (F(".013"), F(".321"))
    n = 288
    assert (n - 30) ** 2 * 114688 >= 1024 * ((cut - 25033103) / F(".321") + F(cut, 256))
    assert 528 + mu0 * n <= 660 and (mu0 * n) ** 2 * F(224, 64) <= (774 - 529) ** 2
    assert 528 + mu1 * 542 <= 660 and (mu1 * 542) ** 2 * F(224, 64) <= (774 - 528) ** 2
    unit = F(9 * 95, 1024 * 10**7)
    p = unit * F(271, 270) / F(".8")
    g = F(".065") - 2 * p * 124 * 774
    assert unit * 1024 / F(".8") < F(".00011")
    assert g > 0 and pc.C.explow(g**2 / (4 * p * 248)) > 2 * 496 * 128 * 1000 * pc.C.Q
    amp = 5952 + 774 - 528
    assert 114688 * (6 * amp * 37 * F(".655") ** 31 + F(1, 4)) < 400000
    B = 224 * 660 * F(31, 2)
    J = 224 * amp * 96
    y = 20 * unit
    assert 1 + y * J + F(pc.C.bigexp(y * B), pc.C.Q) * (J / B) ** 2 < 2**20
    p, z0 = bc.pp.rates[7]
    assert 2 * p * F("1.96") < 1
    return 9 * 40 * P.upper(
        z0 / 2 + 2 * bc.pp.lg(1 / (1 - 2 * p * F("1.96"))) - 110
    ) + F(1, 2**150)


def rare(steps, detectors):
    def record(fn):
        def cost(i, h, line, j0, j, x, y, *slopes):
            assert i == 8 and line == h == 0
            amt = fn(i, h, line, j0, j, x, y, *slopes)
            if j <= 60:
                return amt * (1 + P.upper(F("-30.91")))
            assert y <= 20
            steps.add((line, i, 1, 60))
            old = m.prices
            try:
                if fn is z.center and x == 4:
                    slopes = 1, 0
                    m.prices = partial(so.prices, width=y - x, lam=0, c=F("1.7"), f=0)
                return amt + fn(i, 1, line, j0, 60, x, y, *slopes)
            finally:
                m.prices = old

        return cost

    old = m.central, m.negative, m.aux, a.central
    try:
        m.central, m.negative, m.aux = map(record, (z.center, z.signed, z.auxiliary))
        a.central = (((95, 0, 0, 17), *a.central[0][1:]), a.central[1])
        return a.scheduled(0, 8, 0, steps, detectors)
    finally:
        m.central, m.negative, m.aux, a.central = old


def geometry(t, t0, n, g, k, tail, A, u, j):
    assert n == g == 0
    p = bc.sigma[j]
    f = A / u
    H = bc.determinant(bc.up(2 * t * f), p)
    c = f / (1 - 2 * p * t * f)
    return H, c, c


def costs(steps_used, detectors):
    out = []
    oldprice = o.prices

    def wrap(i, h, j, t, t0, g, n, tail, q, v, Y, k, b=0, d=0, Yq=0, **kwargs):
        if v > 20 and Yq == 0:
            if key == "a":
                Yq = (F("112") + F("26.47") - F("1.5") * rp.upper(x)) / F("1.96")
            else:
                assert key == "c" and x >= 22
                Yq = (F(110) + F("30.86") - F("3.6") * x) / F("1.96")
        return oldprice(i, h, j, t, t0, g, n, tail, q, v, Y, k, b, d, Yq, **kwargs)

    o.prices = wrap
    i = 8
    r = 1
    h = 0
    for key, x, fn, plan, steps in [
        (
            "c",
            F(0),
            m.central,
            rp.central_steps,
            [55, 55, 51, 48, 46, 45, 43, 42, 41, 40, 40, 40],
        ),
        ("n", 7, m.negative, rp.negative_steps, [55, 49, 46]),
        (
            "a",
            rp.start,
            m.aux,
            rp.aux_steps,
            [55, 51, 48, 46, 45, 43, 42, 41, 40, 40, 40],
        ),
    ]:
        for idx, entry in enumerate(plan(r, h, i)):
            y, j0, *slopes = entry
            if key == "a":
                y = min(rp.last, y)
            assert x < y
            j = steps[idx]
            if key == "c":
                slopes = a.central[r][idx][1:3]
                c = F(a.central[r][idx][3], 10)
                lam = rp.free[slopes[1]][0]
            elif key == "n":
                c = F("1.2")
                lam = rp.free[slopes[1]][0]
            else:
                c = F("1.8")
                lam = F("4.8")
            m.prices = partial(
                so.prices,
                width=y - (x or -7) if key == "c" else y,
                lam=lam,
                c=c,
                f=F("1.4") if key == "n" else 0,
            )

            cost = fn(i, h, r, j0, j, x, y, *slopes)
            assert 40 <= j <= 60
            steps_used.add((r, i, h, j))
            detectors.add((r, i, h, j0))
            out.append((j, cost * (1 + P.upper(F("-30.91")))))
            print("B", key, x, y, j0, j, m.logv(cost))
            x = y
        assert x == {"c": rp.end, "n": 37, "a": rp.last}[key] and idx + 1 == len(steps)
    o.prices = oldprice
    return out


def weighted(A, B, high, out):
    assert sb.rare[:2] == (F(1, 200), mu0) and sb.moderate[:2] == (F(1, 40), mu1)
    x = F("90.50")
    y = F("50.50")
    assert all(isinstance(value, F) and value > 0 for value in (A, B, high, out))
    print("Sums", m.logv(A), m.logv(B), m.logv(high))
    assert A * P.upper(x) < 1 and B * P.upper(y) < 1
    assert A + high + out < F(1, 2**130)
    total = (high + out) * P.upper(-F(4096, 200)) + F(1, 2**149)
    lo = F(1, 200)
    for hi, mu, *_ in schedule:
        assert mu1 < mu < mu0 and lo < hi < F(1, 40)
        p = 95 * (mu0 - mu)
        ratio = p / (p + 40 * (mu - mu1))
        total += P.upper(-4096 * lo) * (A + P.upper(-x * (1 - ratio) - ratio * y))
        lo = hi
    total += P.upper(-4096 * lo) * B
    print("Rare", float((A + high + out) * 2**130), "Weighted", float(total * 2**137))
    assert total < F(1, 2**137)


def reset():
    for fn in (
        pc.raw,
        pc.merged,
        m.base,
        o.public,
        o.delta,
        shifted,
        shifted_delta,
        z.rate,
        bc.single,
        P.price,
        m.grade,
    ):
        fn.cache_clear()


def evaluate():
    constants()
    out = (
        m.review()
        + sum(F(1, 2**b) for b in (149, 175, 162, 280))
        + so.exclusion()
        + F(56, 2**160)
        + clips()
    )
    saved = pc.J, o.sharpen, m.public, a.prices, m.prices, bc.peak, o.prices
    steps = set()
    detectors = set()
    try:
        pc.J = 660
        reset()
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
            A = rare(steps, detectors)
            bc.geometry = geometry
            bc.peak = lambda *_: F(0)
            bc.single.cache_clear()
            samples = costs(steps, detectors)
    finally:
        pc.J, o.sharpen, m.public, a.prices, m.prices, bc.peak, o.prices = saved
        reset()
    assert all(40 <= j <= 95 and i == 8 and r in {0, 1} for r, i, h, j in steps)
    count = len(steps) + sum(r == 1 for r, *_ in steps)
    print("Steps", count, "Detectors", len(detectors))
    assert max(count, len(detectors)) <= 256
    saving = so.high_energy() + (1 - mu1) * (cut - 26500000)
    charge = P.upper(F(".001") + (1 - alpha) * F(".05") + F(".11") * F(".02"))
    B = sum(value for j, value in samples)
    high = sum(value * P.upper(-F(9 * j, 10**7) * saving) for j, value in samples)
    weighted(A * charge, B * charge, high * charge, out)


if __name__ == "__main__":
    evaluate()
