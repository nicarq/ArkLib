from fractions import Fraction as Q
from math import comb, factorial

import coupled as c
import highcharge as h
import prescore

assert __debug__
LOSS = Q(49, 100000 * 2**136) + Q(1, 2**1490)


def groups():
    for g in range(7):
        yield tuple(j for j in range(512) if ((j // 8 + 2) % 64) % 7 == g)


def weights(cols):
    den = sum(c.U[j < 80] for j in cols)
    return tuple(sorted({(9 + int(j < 80), c.U[j < 80] / den) for j in cols}))


def lower(cols):
    pairs = weights(cols)
    delta = max(q for _, q in pairs)
    f = Q(1)
    for k in range(1, 5):
        w = 1 - (4 - k) * delta
        step = w * (1 - Q(3, 20) * delta / (w - delta)) ** (27 * (k - 1))
        if k in (2, 3):
            for _, q in pairs:
                u = q / (w - q)
                for y in (Q(23, 20), 1 + (1 - c.FLOOR) / u):
                    val = y * max(c.FLOOR, 1 - u * (y - 1)) ** (k - 1)
                    step = min(step, k * q * val**27)
        f *= step
    return f


def prices():
    assert sorted(j for cols in groups() for j in cols) == list(range(512))
    assert c.POWER == 27 and c.H == 1024 and c.STEP == Q(20087, 20000)
    for cols in groups():
        primaries = {160 + (j // 8 + 2) % 64 for j in cols}
        assert len({i % 10 for i in primaries}) == len(primaries)
        assert all((30 + 160 + (j // 8 + 2) % 64) % 64 == j // 8 for j in cols)
    for n in c.TYPES:
        price = c.price(n)
        for sigma, table in enumerate(
            (c.ROOT / "single.txt", c.ROOT.parent / "l3" / f"direct{n + 2}.txt")
        ):
            cap = (67713, 61413, 71753, 60753)[2 * (n - 9) + sigma]
            slack = cap + 3000 - c.B - (n - 2 - sigma) * c.A
            assert slack >= 17931
            qs = {q for cols in groups() for t, q in weights(cols) if n == t}
            for line in table.read_text().splitlines():
                v, p = map(int, line.split())
                y = Q(p, 10**9) / c.U[n - 9]
                if y < h.LARGE:
                    continue
                factor = max(
                    h.TANGENT
                    * (1 - Q(3, 20) * q / (1 - q)) ** 81
                    * h.marginal(q, y)
                    / (4 * q)
                    for q in qs
                )
                exponent = v - 49 - c.B - (n - 2 - sigma) * c.A - c.H
                assert exponent >= 0
                extra = c.LOW[max(0, v - 49 - cap - 3000)]
                assert price * c.LOW[exponent] * extra >= c.EXP**2 * factor


def total(q, allowance):
    p = q / (q - 1)
    prices = [c.price(n) for n in c.TYPES]

    def image(a):
        return Q(c.plane(a), c.SCALE)

    ordinary = [
        image(q) * image(p) ** (4 + i) * Q(c.HIGH[708 + allowance - c.H], c.EXP)
        for i in range(2)
    ]
    repeat = [
        image(2 * q) ** 2
        * image(2 * p) ** (2 * (4 + i))
        * Q(c.EXP, c.LOW[17931 + c.H - 2 * (2212 + allowance)])
        for i in range(2)
    ]
    result = Q(0)
    for cols in groups():
        den = sum(c.U[j < 80] for j in cols)
        gain = den / (Q(4992, 10) * h.TANGENT * lower(cols))
        a = sum(j < 80 for j in cols)
        count = (len(cols) - a, a)
        for k in range(5):
            factor = gain * comb(4, k) * factorial(k) * c.FLOOR ** (27 * (4 - k))
            for heavy in range(k + 1):
                w = factor
                extra = Q(1)
                for i, n in enumerate((k - heavy, heavy)):
                    w *= (
                        comb(count[i], n)
                        * (c.U[i] * prices[i] * ordinary[i] / den) ** n
                    )
                    extra += n * repeat[i] / ordinary[i]
                result += w * extra
    return result * 2**136


def check():
    prescore.reference()
    rows = (
        (1024, 46872, 96),
        (850, 2865, 6400),
        (710, 352, 149000),
        (600, 78, 1430000),
    )
    for allowance, ceiling, comparison in rows:
        bound = total(Q(3), allowance)
        assert bound < Q(ceiling, 10**6)
        assert (
            comparison**2 * Q(ceiling, 10**6) ** 3 < (Q(992, 1000) - 2**136 * LOSS) ** 3
        )
        print(allowance, float(bound), comparison, flush=True)
    prices()


if __name__ == "__main__":
    check()
