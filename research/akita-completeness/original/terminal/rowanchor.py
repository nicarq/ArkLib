from fractions import Fraction as F
from functools import cache

from coherent import pp

assert __debug__


def checkratio():
    b = F(".073")
    assert 2 * F(".63") * b / 113 < F(".00082")
    assert 2 * F(".63") * b / (123 - 64) < F(2, 1230)
    for i in range(280, 600):
        y = F(i, 100)
        assert (15 + pp.upper(y + F(".01"))) / 32 < 1 / pp.upper(-b * y * y)
    assert (1 + 15 * pp.upper(-6)) * pp.upper(1 / (4 * b)) < 32
    assert 31 * F("3.3") / 128 > F(".2625") * 3


@cache
def overhead(m):
    a = F(126, 126 - m)
    r = F(126 - m, 123 - m) / F(126, 123)
    return F(".63") * pp.lg(a) + pp.lg(r)


def terms(t, p, m, R):
    k = F(128 * 127, m * (128 - m))
    y = (p * t * k) ** 2 * R / 2
    if y >= 1:
        return None
    z = pp.root(1 / (1 - y))
    return overhead(m), 2 * (z - 1) / (k * R)


@cache
def extra(t, g, n, angular):
    p = F(".283") if angular else F(".2625")
    ceiling = 8
    normal = []
    for m in range(2, 11 if angular else 30):
        a = terms(t, p, m, ceiling)
        if a is not None:
            u, b = a
            normal.append((12 - n) * u + min(42, (12 - n) * ceiling) * b)
    val = min(normal)
    if n:
        assert not angular
        w = 1 - g
        mark = []
        for m in range(4, 65):
            a = terms(t / w, p, m, ceiling)
            if a is not None:
                u, b = a
                mark.append(w * n * (u + ceiling * b))
        val += min(mark)
    return val + (0 if angular else pp.rates[-1][1])


def sample():
    from roleprice import (
        C,
        J,
        P,
        aux_steps,
        central_steps,
        grade,
        limits,
        negative_steps,
        settings,
        top,
    )

    old = P.steps
    data = {}
    try:
        with settings():
            C.Jbound = J
            for r in range(3):
                for h in (0, 1):
                    for i in range(1, 9 if h else 11):
                        for _, j, *_ in (
                            central_steps(r, h, i)
                            + negative_steps(r, h, i)
                            + aux_steps(r, h, i)
                        ):
                            P.steps = P.steps[:i] + (j,) + P.steps[i + 1 :]
                            grade.cache_clear()
                            t, g, n = grade(i, h)
                            assert F(".03") <= t <= top
                            A = limits(g, n)[0]
                            for a in range(1 if n else 2):
                                p = F(".283") if a else F(".2625")
                                x = (p * t * A - extra(t, g, n, a)) * 128 / (31 * t)
                                key = (int(t * 1000) // 10, n)
                                data[key] = min(data.get(key, 1000), x)
    finally:
        P.steps = old
    for k, v in sorted(data.items()):
        j, n = k
        target = (83, 87, 94, 97, 100, 101, 103)[j - 3] + 15 * n
        assert v >= target
        print(j, n, target, float(v))


if __name__ == "__main__":
    checkratio()
    sample()
