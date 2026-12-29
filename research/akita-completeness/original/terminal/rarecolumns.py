import sys
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

sys.path.extend(
    str(Path(__file__).resolve().parents[1] / s) for s in ("l3", "universal")
)
from certificate import P, cos_range
from residuebound import ex, expected, logup, weight

assert __debug__
alpha = F(".99")
D = F("10.65")
D2 = F("24.6")


def root(x):
    scale = 10**12
    return F(isqrt(x * scale**2 // 1) + 1, scale)


def physical():
    costs = []
    for n, lo, mid, k in [(171, 970000, 1885000, 72), (1024, 5355000, 8265000, 27)]:
        a = F((lo - 22 * 224 * n) ** 2, 2 * 1024 * (32 + 96 * 4) * n)
        t = F(k, 100000)
        b = t * F(84, 224) * (mid - n * 224 * F(43, 2)) - n * logup(expected(t))
        assert min(a, b) > 109
    first = (
        F(7, 4) * (970000 + 1885000 + 171 * 224 * 64) + 90000 + 370000 + 171 * 2688
    ) * weight
    assert first <= D * alpha * 10**6
    total = (F(7, 4) * (5355000 + 8265000 + 7820000) * weight + 3450000) / (
        alpha * 10**6
    )

    def mg(y):
        return logup(sum(ex(y * (i * i - F(43, 2))) for i in range(-8, 8)) / 16)

    for row, (k, bound) in enumerate(
        [
            (900, 806000),
            (900, 1147000),
            (850, 1743000),
            (530, 2827000),
            (900, 1318000),
            (900, 293000),
        ],
        6,
    ):
        cells = range(512 * row - 3312, 512 * (row + 1) - 3312)
        use = [i for i in cells if 0 <= i < 2400]
        n = sum(
            not (i // 80 in (*range(12), 14, 15, *range(23, 30)) and i % 80 >= 32)
            for i in use
        )
        t = F(k, 10**6)
        assert (
            t * (bound - 224 * n * F(43, 2))
            - F(n, 7) * (32 * mg(7 * t) + 96 * mg(14 * t))
            > 109
        )
        energy = (
            bound
            + (len(use) - n) * 56
            + 240 * 224 * 64 * (row == 6)
            + 192 * 224 * (row == 11)
        )
        cost = energy * 2 * weight / (alpha * 10**6)
        assert cost < D
        costs.append(cost)
    print(
        "Diagonal",
        float(first / (alpha * 10**6)),
        float(root(D * total + sum(x * x for x in costs))),
    )
    assert D * total + sum(x * x for x in costs) <= D2 * D2
    assert (14 * ex(F(".013")) + 6 * F("1.001")) * ex(-F(109, 64)) ** 64 < F(1, 2**150)


def harmonics():
    coefficients = []
    for i in range(128):
        offset = 4 * (i % 16)
        j = i // 16 % 4
        a = i // 64
        coefficients.append((offset + j + 64 * a, i))
        if j:
            coefficients.append((offset + 4 - j + 64 * (1 - a), i + 128 * a))

    def norm(values, upper=True):
        def axis(k):
            lo, hi = map(
                sum, zip(*(cos_range(j - k, 256) for j in values), strict=True)
            )
            if upper:
                return max(lo * lo, hi * hi)
            return max(0, lo, -hi) ** 2

        return F(axis(0) + axis(64), P**2)

    assert norm([a for _, a in coefficients], False) >= F(".89") * 64 * 224
    vals = []
    for b in range(16):
        rows = [
            [a - (1 + 4 * b + 64 * j) * i for i, a in coefficients] for j in range(4)
        ]
        v = (
            sum(norm(row) for row in rows) / 2
            + norm([entry for row in rows for entry in row]) / 8
        ) / 128**2
        vals.append(root(v / (1 - F(".181") * v)))
    print(
        "Harmonic",
        float(vals[0]),
        float(sum(vals)),
        float(root(sum(x * x for x in vals))),
    )
    assert max(vals) < F("1.031") and sum(vals) < F("2.072")
    assert sum(x * x for x in vals) < F("1.083") ** 2


if __name__ == "__main__":
    harmonics()
    physical()
