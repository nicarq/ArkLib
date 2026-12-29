from collections import Counter

from dualcert import adj, rate, rise
from tilted4 import F, Q, bigexp, ceil, explow, log

assert __debug__


def layout():
    for c in range(3):
        js = range(c, 512, 3)
        free = {(512 * r + j) // 3 for r in [c, c + 3] for j in js if j < 510}
        fixed = {
            (512 * r + j) // 3
            for r in range(6)
            for j in js
            if (512 * r + j) % 3 or j >= 510
        }
        assert len(free) == 340 and free.isdisjoint(fixed)


def moment(f, t, charge):
    b = F(2 * f + 3, 4)
    u = 5 / (t * b)
    d = 1 - F(4928 * t, 10**6)
    assert 0 < u < 1 and 0 < d < 1
    assert d * (1 - u) * 2 * b <= F(".88") * f
    gap = t * ((1 - u) * b - F("3.16") / d)
    assert gap > charge
    assert explow(gap - charge) * u**5 * d**170 >= Q


def tier(f, step, whole, bound):
    lam, norm = 24, 47
    D = 1454 + 2 * f
    assert (D - 2 * f - 47) ** 2 >= 7 * 128 * norm**2
    a, m = F(".27"), F(".2461")
    p = a / (1 + a)
    beta, T = m + F(2, 1230), F(".13")
    opt = []
    now = adj(a)
    for j in range(40, step + 1, 10):
        t, L = rate(j, whole)
        t = F(ceil(t * 10**6), 10**6)
        L -= F(603, 10**6)
        w = 2 * t * F(".283") * f
        assert w + 2 * beta * t * f < 1
        heat = F(ceil(10**6 * rise(w) / 2 * (norm / f) ** 2), 10**6)
        base = (
            now
            + (p + F(2, 1230)) * t * D
            + p * (1 - 3 * p) * t**2 * norm**2 / 2
            - L
            - 324 * t
            + heat
        )
        slope = 1 - 2 * beta * T * lam / (1 + 2 * beta * lam * (T - t))
        opt.append((base, slope))
    total = 0
    radii = Counter(
        2 * (i * i + j * j)
        for i in range(-14, 15)
        for j in range(-14, 15)
        if 2 * (i * i + j * j) <= 370
    )
    for r, count in radii.items():
        q = F(ceil(1000 * min(base - r * slope for base, slope in opt)), 1000)
        assert q < 0
        total += F(count * Q, explow(-q))
    tail = 41 * F(Q, explow(F(".30") * 370)) * 64
    total = (total + tail) * F(200, 314) * F(bigexp(F(".031")), Q)
    print("log", f, log(float(total)), flush=True)
    assert total * bigexp(bound) < Q


if __name__ == "__main__":
    layout()
    moment(10, 45, 8)
    moment(11, 43, 30)
    moment(14, 61, 108)
    for whole in [1, 2]:
        tier(10, 100, whole, F("92.68"))
        tier(11, 90, whole, F("91.30"))
        tier(14, 70, whole, F("73.84"))

    def exp(x):
        return F(Q, explow(F(x)))

    total = (
        exp("92.68")
        + exp(94)
        + 60 * F("2.02") * (exp("99.30") + exp("103.84") + 41 * exp(108))
    )
    print("total", log(float(total)))
    assert total * bigexp(F(92)) < Q
