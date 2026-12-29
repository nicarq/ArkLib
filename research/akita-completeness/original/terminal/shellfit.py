from fractions import Fraction as F
from itertools import pairwise
from math import comb, factorial, lcm

angles = (F(".195"), F(".65"), F("1.383"))
coeffs = (F(".794"), F(".702"), F(".267"))
free = F(".178")
fits = (
    (
        (999999666, -194998113, 9503799, -204757, 2256),
        (8420, 999952369, -97438069, 3138082, -45033),
        (-999958388, 1194764412, -204199559, 9560037, -176299),
        (999971760, -194894182, 9417681, -180159),
        (164610000, -6970000),
    ),
    (
        (999886425, -649352670, 104773911, -7199172, 216152),
        (825931, 995280442, -318771307, 32046839, -1208305),
        (-996030848, 1627249455, -725463395, 97830294, -4480463),
        (997212588, -639394349, 96522408, -4842254),
        (148090000, -16040000),
    ),
    (
        (996370501, -1362009113, 449971736, -58739785, 2905348),
        (11568827, 932647709, -600131739, 110880399, -6695270),
        (-946979143, 2071870555, -1434218294, 320758886, -22393586),
        (960430802, -1228156851, 339061237, -27059866),
        (106300000, -17960000),
    ),
)
errors = (
    (1, 10, 43, 30, 250),
    (115, 828, 3975, 2790, 10620),
    (3633, 11580, 53050, 39590, 85200),
)


def positive(poly, length):
    n = len(poly) - 1
    b = [
        sum(poly[j] * length**j * F(comb(i, j), comb(n, j)) for j in range(i + 1))
        for i in range(n + 1)
    ]
    den = lcm(*(x.denominator for x in b))

    def certify(row, k):
        if min(row) >= 0:
            return
        assert row[0] >= 0 and row[-1] >= 0 and k > 0
        left = []
        right = []
        while row:
            left.append(row[0] << (len(row) - 1))
            right.append(row[-1] << (len(row) - 1))
            row = [x + y for x, y in pairwise(row)]
        certify(left, k - 1)
        certify(right[::-1], k - 1)

    certify([int(x * den) for x in b], 16)


def series(a, k, n):
    return [(-a) ** i / F(factorial(i) * factorial(i + k)) for i in range(n + 1)]


def _weight(coeffs, free):
    length = F("5.452")
    assert F(169, 31) < length and 16 * length < 88
    f = [
        sum(r)
        for r in zip(
            *(
                [b * x for x in series(a, 0, 49)]
                for a, b in zip(angles, coeffs, strict=True)
            ),
            strict=True,
        )
    ]
    f[0] += free
    assert max(angles) * 88 < 50**2
    positive(f, 88)


def polynomials():
    _weight(coeffs, free)
    length = F("5.452")
    for a, fit, err in zip(angles, fits, errors, strict=True):
        base = series(a, 0, 18)
        approx = [
            base,
            [0] + series(a, 1, 18),
            [x - y for x, y in zip([0] + base, base + [0], strict=True)],
            base,
            series(a, 3, 18),
        ]
        assert a * length < 8
        for idx, (data, cap, model) in enumerate(zip(fit, err, approx, strict=True)):
            q = [
                x - F(y, 10**9)
                for x, y in zip(model, list(data) + [0] * len(model), strict=False)
            ]
            u = F(cap, 10**6) - F(1, 10**10)
            assert 32 * F(8**19, factorial(19) ** 2) < F(1, 10**10)
            if idx == 4:
                z = [u * u] + [0] * (2 * len(q) + 1)
                for i, x in enumerate(q):
                    for j, y in enumerate(q):
                        z[3 + i + j] -= a**3 * x * y
                positive(z, length)
            else:
                for sign in (-1, 1):
                    positive([u + sign * q[0]] + [sign * x for x in q[1:]], length)


if __name__ == "__main__":
    polynomials()
