import sys
from fractions import Fraction as F
from math import ceil
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parents[1] / "l3"))
from certificate import P, sin_range

assert __debug__
G = F(".993612")


def sin(k):
    return F(sin_range(k)[0], P)


def up(x):
    return F(ceil(x * 10**10), 10**10)


def check():
    l = {k: up(1 / (2 * sin(2 * k))) for k in range(16, 256, 16)}
    m = {k: up(1 / (32 * sin(2 * k))) for k in range(1, 256) if k % 16}
    assert sum(l.values()) < 15 and sum(m.values()) < 28
    assert all(x > 0 for x in [*l.values(), *m.values()])
    assert max(m[1], m[255]) < F("2.58") and F("5.224") * G**464 + 28 * G**1364 < F(
        ".5"
    )
    assert max(m[127], m[129]) < F(".032")
    ul = sum(
        a * b * G ** (464 if (u + v) % 128 in (1, 127) else 1364)
        for u, a in l.items()
        for v, b in m.items()
    )
    um = F(15 * 28) * G**3264 + F(1, 2) * (
        F(6, 15**11) + 2 * F(".032") * G**341 + 28 * G**1364
    )
    print(float(ul), float(um), float(ul + 127 * um))
    assert ul + 127 * um < F("1.2")
    assert 32 * (341 - 239) == 3264
    b = F(1, 512)
    A = F("1.806")
    u = F(".1612")
    v = F(".0816")
    w = F(".0551")
    for c, k in [(197, ".00011"), (239, ".00074")]:
        j = 2 * b * (A / F(14**11) + F(".004") * G**341 + A * G**1364) + b * b
        j += A * A * G ** (16 * (341 - c)) + 4 * w * A * G ** (10 * (341 - c))
        j += 8 * u * v * G ** (5 * 341 - 4 * 136) + 4 * v * v * G ** (8 * 341 - 8 * 136)
        assert j < F(k)


if __name__ == "__main__":
    check()
