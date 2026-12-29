from fractions import Fraction as F

from shellfit import coeffs, free, polynomials, positive
from shellfour import v
from shellgram import gram
from shelltilt import _coefficient, bounds, distant, dot, up

assert __debug__
w = F("3.5")
K = F("11.01")


def endpoint():
    data, cov = gram()
    x = -w - 2
    mean = 1 + w + dot(data[0], (x, 1, 0))
    sd = up(cov(0, 0, 1, 1) + 2 * x * cov(0, 0, 1, 0) + x * x * cov(0, 0, 0, 0))
    base = mean + F(".637") * sd
    b = F(".29")
    prior = distant((-1 - w, 1, 0), data, cov, b)[0]
    assert prior < F(".000001")
    off = prior + F(".637") * b
    rest = v * (w * F(".628") - 1)
    assert base < F("-.0795") and off < F(".185") and rest > F("1.168")
    assert base + off * off / rest < 0
    print("endpoint", float(base), float(off), float(rest))


def combined():
    nu = F("1.111")
    assert 6 * nu / (w - 1) <= 6 - 3 * nu
    for j in range(1000):
        x = F(j, 1000)
        M = 11 - 4 * x * x
        z = 6 * (w + nu * (x + F(1, 1000)))
        assert max(0, z - 2 * K) ** 2 < 4 * (K - 9) * (K - M)


def loss(eps, d, a, j, t, b, u):
    eps = eps / F(".9927") + F(".000265")
    assert 0 < d < j and 0 < d < a
    assert (
        3 * a * a - K - (1 + a * a) * d * (2 * a - d)
        > eps * F("4.849") * a * a * (a - d) ** 2
    )
    poly = [d, -1]
    for a0, a1 in [(j, 1), (j, 1), (2 * j - d, -1)]:
        poly = [a0 * x + a1 * y for x, y in zip(poly + [0], [0] + poly, strict=True)]
    poly = [x * t for x in poly]
    poly[0] += b + d
    poly[1] -= 1
    positive(poly, 20)
    assert 1 + t * (20 + j) ** 2 * (2 * j - d - 20) < 0
    assert (
        b * eps
        + t * (K - 3 * j * j)
        + (2 * t * j * (1 + j * j) - u) ** 2 / (4 * t * (1 + j * j))
        < 0
    )
    return d, u * d


def verify():
    endpoint()
    combined()
    polynomials()
    source = bounds()
    rare = loss(
        *map(F, (".005", ".2525", "3.29023", "2.7661", ".0023783", "5.0655", ".1027"))
    )
    common = loss(*map(F, (".025", ".115", "2.909", "2.72", ".0192", "8.352", ".85")))

    def shifted(mu):
        return mu / (1 - mu / 256)

    assert _coefficient(source, coeffs, free, *rare) > shifted(F(".454"))
    weights = (F(".65"), F(".35"), F(0))
    assert _coefficient(source, weights, F(".175"), *common) > shifted(F(".176"))


if __name__ == "__main__":
    verify()
