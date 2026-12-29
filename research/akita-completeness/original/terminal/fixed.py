import sys
from ast import literal_eval
from fractions import Fraction as F
from math import comb, factorial
from pathlib import Path

assert __debug__
ROOT = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1]
COS = literal_eval(
    (ROOT / "Roots.lean").read_text().split("#", 1)[1].split("end", 1)[0]
)
assert len(COS) == 256
D = 1 << 48


def projections(n, p, r):
    return [
        [
            abs(COS[(n * (k + 48 * (k >= 16)) - p) % 256]) + 1
            if a == 0
            else abs(
                COS[(n * (k + 48 * (k >= 16) + 16 * a) - p) % 256]
                + COS[(n * (k + 48 * (k >= 16) - 16 * a) - p) % 256]
            )
            + 2
            for a in range(4)
        ]
        for k in range(0, 32, r)
    ]


def row(n, r):
    size = 64 // r
    a = [[0] * (size + 1) for _ in range(5)]
    for p in range(128):
        u = projections(n, p, r)
        x = sorted((v[i] for v in u for i in (0, 2)), reverse=True)
        y = sorted((v[i] for v in u for i in (1, 3)), reverse=True)
        z = sorted((v[i] + v[i + 1] for v in u for i in (0, 2)), reverse=True)
        for k in range(size + 1):
            for m, w in enumerate(
                [sum(x[:k]), sum(x), sum(x) + sum(y), sum(z[:k]), sum(x) + sum(y[:k])]
            ):
                a[m][k] = max(a[m][k], w)

    def result(v):
        h = [0]
        for _ in range(r):
            z = [0] * (len(h) + size)
            for i, x in enumerate(h):
                for j, w in enumerate(v):
                    z[i + j] = max(z[i + j], x + w * w)
            h = z
        return 1 + 64 * r * h[41] // (COS[1] - 1) ** 2

    return tuple(result(v) for v in a)


def groups(s, e, d, h, t):
    return (2 * s + e, s + e + d, s + e + h + t, 2 * s + 2 * e)


def verify():
    for r in [1, 4]:
        costs = [row(n, r) for n in range(1, 128, 2)]
        single = tuple(max(v) for v in zip(*costs))
        cap = tuple(max(v) for v in zip(*(groups(*row) for row in costs)))
        assert single[2] <= (818006 if r == 1 else 818745)
        assert cap == (
            (409465, 1117058, 1433330, 598104)
            if r == 1
            else (427886, 1127093, 1484231, 616696)
        )
        print(r, "single", *single)
        print(r, "fixed", *cap)
    print("trace", groups(4672, 6144, 14336, 9920, 11392))


def exp_lower(t):
    return sum(F(t**k, factorial(k)) for k in range(80))


def trace():
    def upper(t):
        return exp_lower(t) + 2 * t**80 / factorial(80)

    def digit(w):
        return sum(upper(F(w * i * i, 128)) for i in range(-8, 8)) / 16

    x = digit(1) ** 32 * digit(2) ** 96
    assert x < exp_lower(F(428, 10))
    assert 4 * F(428, 10) + 12 + F(224, 128) < 214
    assert 5 * F(428, 10) == 214
    assert F(2**16, 2**32 - 99) ** 256 < F(1, 2**3800)


def random():
    assert F(comb(115, 31), 2**98) ** 40 < F(1, 2**190)
    assert 5 * 128 * 99 * 1001 < 2**32
    assert F(1, 1 - F(4760, 8000)) < exp_lower(F(91, 100))
    assert F(3584, 3240) + F(91, 100) < F(202, 100)
    assert F(224 * 64, 8000) < F(18, 10)
    assert 5 * F(202, 100) < 11
    assert 5 * F(475, 100) < 24
    assert F(3584, 3240) + 4 * F(91, 100) < F(475, 100)
    assert 3584 <= 60**2 and 4 * 3 * 64 * 4 * 7 <= 147**2
    assert F(207**2, 3240) + F(91, 100) + 3 * F(202, 100) + F(18, 10) < 23
    assert F(207**2, 3240) + 4 * F(91, 100) + 3 * F(475, 100) + F(18, 10) < 34


if __name__ == "__main__":
    verify()
    random()
    trace()
