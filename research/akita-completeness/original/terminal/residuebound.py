import sys
from fractions import Fraction as F
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parents[1] / "universal"))

from earlytrace import ex, hconst, logup
from linearphase import amplitude, wave
from rawcaps import bins

assert __debug__
weight = F("1.027")
targets = (190000, 1205000, 7820000, 270000)


def high():
    choices = [(F(j, 100), logup(F(100, 100 - j))) for j in range(50, 100)]
    worst = 0
    for k, (h, m) in enumerate(bins(), 1):
        cap = m + 112 * h + 4422 * 10**6
        tr = 224 * (h + 181 * 10**6)
        cost = min(
            F(".525") * cap * (111 + F("1.694") - k + F(tr, 2 * cap) * a) / u
            for u, a in choices
        )
        worst = max(
            worst,
            min((224 * 1024 * hconst(b) + cost) / b for b in range(44000, 65001, 100)),
        )
    print(float(worst))
    assert worst < targets[2]


def expected(t):
    a = amplitude(F(84, 224) * t, 0)

    def at(n):
        return sum(
            x * (v + w)
            for x, v, w in zip(a, wave(155, n, True), wave(155, n, False), strict=True)
        )

    return a[0] + (3 * at(0) + at(155)) / 4


def response():
    for n, d, h, low, j in [
        (1024, 6, targets[1], targets[0], 33),
        (171, 1, 370000, 90000, 91),
    ]:
        t = F(j, 100000)
        M = n * logup((expected(t) + expected(-t)) / 2) - t * h + d * logup(4)
        L = -F((low - 42 * n) ** 2, 2 * 1024 * 78 * n) + d * logup(4)
        print(float(M), float(L))
        assert max(M, L) < -110


def image():
    def g(y):
        return logup(sum(ex(y * (i * i - F(43, 2))) for i in range(-8, 8)) / 16)

    for sign in (-1, 1):
        t = F(".00090")
        x = 7 * t * sign
        q = F(1392, 7) * sum(
            n * (3 * g(x * k / 4) + g(-3 * x * k / 4)) for k, n in [(1, 8), (2, 24)]
        )
        value = q + 6 * logup(4) - targets[3] * t
        print(float(value))
        assert value < -110


def geometry():
    assert 1 / (1 - 2 * F(".091") * F("21.25") * 6468 / 10**6) <= weight
    for j in range(4):
        b = [(1 + (i % 4 != 0)) * (F(1, 4) - int(i // 4 % 4 == j)) for i in range(128)]
        assert sum(b) == 0 and sum(x * x for x in b) == 78
        for sign in (-1, 1):
            assert sum(max(0, sign * x) for x in b) == 42
            for k in range(128):
                assert sum(
                    max(0, sign * x) for i, x in enumerate(b) if (i + k) % 64 < 16
                ) == F(42, 4)
    assert 26 * ex(F(".013")) + 2 * F("1.001") < 32
    assert 256 * 32 * ex(F(-110, 64)) ** 64 + 2 * 110 * ex(F(-111, 64)) ** 64 < F(
        1, 2**140
    )
    a, b, c, d = targets
    assert weight * (a + b + F(c, 4)) / 10**6 <= F("3.45")
    assert weight * (90000 + 370000 + 171 * 2688) / 10**6 <= 1
    assert weight * (2 * (90000 + 370000) + 171 * 3584) / 10**6 <= F("1.60")
    assert weight * (240 * 2688 + d + 192 * 42) / 10**6 <= 1
    assert weight * (240 * 2688 + 2 * d + 2 * 192 * 42) / 10**6 <= F("1.35")
    assert weight * (240 * 3584 + 4 * d + 2 * 192 * 56) / 10**6 <= F("2.10")


if __name__ == "__main__":
    high()
    response()
    image()
    geometry()
