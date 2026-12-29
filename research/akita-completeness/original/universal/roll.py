import sys
from pathlib import Path

sys.path.extend(
    str(Path(__file__).resolve().parents[1] / z) for z in ("l3", "terminal", "rank")
)
from fractions import Fraction as Q
from math import ceil

from earlier import G, abs_hat


def moments(rows):
    d = 31 * rows
    r = [(i + 136) % 256 - 136 for i in range(256)]
    a = [abs_hat(r, i) for i in range(256)]
    b = [abs_hat([x * x for x in r], i) for i in range(256)]
    h = sum(a[4:125]) + sum(a[132:253])
    t = sum(b[4:125]) + sum(b[132:253])
    alias = sum(a[125:132])
    alias2 = sum(b[125:132])

    def unit(e):
        x = (
            a[0]
            + 2 * sum(a[i] * G ** (e * i * i) for i in [1, 2, 3])
            + h * G ** (16 * e)
            + alias * Q(1, 15**rows)
        )
        y = (
            b[0]
            + 2 * sum(b[i] * G ** (e * i * i) for i in [1, 2, 3])
            + t * G ** (16 * e)
            + alias2 * Q(1, 15**rows)
        )
        z = 2 * sum(
            a[i] * Q(523, 1000) * i * e * G ** ((e - 4) * i * i) for i in [1, 2, 3]
        ) + 4 * e * (h * G ** (16 * (e - 4)) + alias * Q(1, 15 ** (rows - 1)))
        return x, y, z

    def vals(e):
        x, y, z = unit(e)
        return [ceil(x * x * 1000), ceil(y * 1000), ceil(z * 1000)]

    v = {e: vals(e) for e in range(d, 2 * d + 1)}

    gap = 67000 if rows == 5 else 38000
    for e, z in v.items():
        for k in range(3):
            assert (
                d * (z[k] - gap * (k == 2))
                <= (2 * d - e) * v[d][k] + (e - d) * v[2 * d][k]
            )
    return [
        ceil(Q(v[d][k] + 3 * v[2 * d][k], 4000)) + (gap // 1000) * (k == 2)
        for k in range(3)
    ]


def averages():
    assert 2 * Q(22, 7) * Q(85, 4) / 256 < Q(523, 1000)
    assert moments(5) == [680, 6869, 2128]
    assert moments(6) == [475, 6522, 1800]
    assert 4 * 448 * 680 <= 1110**2
    assert 4 * 224 * (680 + 475) <= 1018**2
    assert 448 * (Q(85, 4) * Q(1085, 4) + 6869 + 2 * 2128) <= 7600000
    assert 224 * (Q(85, 4) * Q(7 * 341, 4) + 6869 + 6522 + 2 * (2128 + 1800)) <= 7600000
    print("residual moment checks passed")


if __name__ == "__main__":
    averages()
