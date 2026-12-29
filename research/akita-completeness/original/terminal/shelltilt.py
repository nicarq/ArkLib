from fractions import Fraction as F
from math import factorial, isqrt, lcm

from shellfit import _weight, angles, coeffs, errors, fits, free, polynomials
from shellgram import gram, harmonics

assert __debug__


def up(x):
    return F(isqrt(x * 10**18 // 1) + 1, 10**9)


def triple(row):
    return tuple(F(x, 10**9) for x in row)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def distant(Q, vals, cov, b):
    base = [dot(x, Q) for x in vals[1:]]
    slope = [sum(cov(i, 0, p, 0) * x for p, x in enumerate(Q)) for i in range(1, 64)]
    err = []
    for y in (base, slope):
        z = sum(y) / 63
        err.append(up(sum((v - z) ** 2 for v in y)))
    raw = [
        [
            sum(
                x * y * cov(i, j, p, q)
                for p, x in enumerate(Q)
                for q, y in enumerate(Q)
            )
            for j in range(1, 64)
        ]
        for i in range(1, 64)
    ]
    avg = [sum(row) / 63 for row in raw]
    s = sum(avg) / 63
    den = lcm(
        *(x.denominator for row in raw for x in row),
        s.denominator,
        *(x.denominator for x in avg),
    )
    M = [
        [int((z - x - y + s) * den) for z, y in zip(row, avg, strict=True)]
        for row, x in zip(raw, avg, strict=True)
    ]
    for _ in range(3):
        M = [[dot(x, y) for y in M] for x in M]
        den *= den
    assert max(sum(map(abs, row)) for row in M) <= b**16 * den
    return err


def bounds():
    vals, cov = gram()
    V = [[cov(0, 0, i, j) for j in range(3)] for i in range(3)]
    v = V[0][0]
    assert F(".05253") < v < F(".05254")
    m, G = harmonics()

    def data(a, fit, err, b):
        scalar = []
        for row, u in zip(fit[:3], err[:3], strict=True):
            q = triple(row)
            c = dot((1, 1, *vals[0]), q)
            h = dot(V[0], q[2:]) / v
            sd = up(dot([dot(r, q[2:]) for r in V], q[2:]) - v * h * h)
            scalar.append((c, h, sd, F(u, 10**6)))
        Q = triple(fit[3])[1:]
        mean, lin = distant(Q, vals, cov, b)
        e = mean + F(".15") * lin / v + F("1.18") * F(err[3], 10**6)
        r = triple(fit[4])
        z = dot(m, r)
        t = dot([dot(j, r) for j in G], r)
        assert F(".637") ** 2 >= 1 / F(".7115") - 1
        third = F(err[4], 10**6) + up(a**3 * (abs(z) + F(".637") * up(t)) ** 2)
        assert (a * F("5.452") / 42) ** 2 < F(".034")
        tail = (
            a**5
            * F("5.452")
            * vals[0][2]
            / (F(".7115") * factorial(5) ** 2 * F(".966"))
        )
        return scalar, b, e, third**2 + tail

    return [
        data(a, fit, err, F(b))
        for a, fit, err, b in zip(
            angles, fits, errors, (".02852", ".06316", ".07266"), strict=True
        )
    ]


def _coefficient(source, coeffs, free, cutoff, error):
    _weight(coeffs, free)
    alpha = F(".7115")
    p = F(31, 128)
    a = p * F(30, 127)
    assert a / p**2 / alpha < F("1.18") ** 2
    assert F("16.5") * (F(".005") / F(".9927") + F(".000265")) ** 3 < F(".0396") ** 4
    assert 16 * F(3**128, factorial(128)) < F(1, 10**40)
    rho = error * (free + sum(coeffs)) + F(1, 10**20)
    best = 1
    for t in range(711, 1000, 10):
        beta = F(".628") * a / p**2 / F(t + 10, 1000)
        budget = 1 / max(F(t, 1000), alpha) - 1
        assert budget * F(".05254") < F(".15") ** 2
        for j in range(-75, 75):
            x = F(2 * j + 1, 1000)
            r = F(".001")
            rest = budget - max(abs(x) - r, 0) ** 2 / F(".05254")
            if rest < 0:
                continue
            k = up(rest)
            lo = hi = L = H = off = non = 0
            mass = free + F(1, 10**20)
            for (scalar, b, e, tail), a0, w in zip(source, angles, coeffs, strict=True):

                def box(item, x=x, r=r, k=k):
                    c, h, sd, err = item
                    y = c + x * h
                    z = r * abs(h) + k * sd + err
                    return y - z, y + z

                (u, v), (s, t0), (low, h) = map(box, scalar)
                assert 0 < u <= v and 0 < s <= t0 and low <= h < 0
                mass += w * v**4
                lo += w * u**2 * a0 * s**2
                hi += w * v**2 * a0 * t0**2
                L -= w * u**3 * h
                H -= w * v**3 * low
                off += w * v**3 * (b * k + e)
                non += w * v**2 * tail
            g = (lo + hi) / 2 + max(F(0), x) / 25
            delta = max(abs(F(63, 64) * g - L), abs(F(63, 64) * g - H))
            z = up(
                4 / beta * (F(64, 63) * delta**2 + off**2)
                + 12 * ((g - lo) ** 2 + non**2)
            )
            value = 4 * g / (mass + (z + rho) / cutoff)
            if value < best:
                best = value
                rec = t, j
    print("plane coefficient", float(best), rec)
    return best


def certify(shortfall=False):
    polynomials()
    cutoff = F(".235") if shortfall else F(".19")
    error = F(".115") * cutoff if shortfall else F(".0396")
    best = _coefficient(bounds(), coeffs, free, cutoff, error)
    assert best >= (F(".438") if shortfall else F(".357"))


if __name__ == "__main__":
    certify()
