from functools import cache
from math import ceil, comb, isqrt

from rawlinear import ex
from renyiphase import D, F, G, s, scores, weights

assert __debug__
fraction = F(".935")
power = 1400
charge = F(".08")


def support():
    row = [comb(32, i) * comb(96, 31 - i) for i in range(32)]
    freq = [1]
    for _ in range(5):
        out = [0] * (len(freq) + 31)
        for i, a in enumerate(row):
            for j, b in enumerate(freq):
                out[i + j] += a * b
        freq = out
    return freq


def envelope():
    counts = support()
    tails = [2**490] * 1001
    v = [G ** (310 - i) for i in range(131)]
    for low in range(39):
        for high in range(39, 131):
            bound = max(
                ceil(
                    1000
                    * (v[low] + (m - low) * (v[high] - v[low]) / (high - low))
                    / (v[0] + m * (v[130] - v[0]) / 130)
                )
                for m in (F("38.75"), F(39))
            )
            cost = 64 * (sum(counts[:low]) + sum(counts[high + 1 :]))
            tails[bound] = min(tails[bound], cost)
    for j in range(1, len(tails)):
        tails[j] = min(tails[j], tails[j - 1])
    n = 1000 * fraction
    assert n.denominator == 1
    total = (
        1
        + sum(
            ex((F(j + 1, 1000) - fraction) * power / 128) ** 128 * tails[j]
            for j in range(int(n), 1000)
        )
        / 2**490
    )
    assert total * ex(-charge) < 1
    print(float(total))


@cache
def check(L):
    a, _, _, k, _ = scores(L)
    b = []
    for j, h in enumerate(weights()):
        x = s * (1 + int(j % 4 != 0))
        t = (L * h + x * 16 / 15) ** 2 + (F("5.37") * x) ** 2
        b.append(F(isqrt(ceil(D**2 * t)) + 1, D))
    assert sum(b) == a
    z = max(sum(y for j, y in enumerate(b) if (j + i) % 64 < 16) for i in range(64))
    assert F("38.75") <= 155 * z / a <= 39
    unit = 2048 * F("2.388")
    assert k >= unit * (a * G**310 + F(155, 130) * z * (G**180 - G**310))
    assert unit * max(b) * G**180 <= F(".026") * k * fraction


if __name__ == "__main__":
    envelope()
    for n in (0, 150, 180, 200, 220, 230, 280, 300, 320, 330, 340, 350, 360, 416, 480):
        check(F(n, 100))
