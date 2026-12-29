import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))

from certificate import P, cos_range
from earlier import abs_hat

from terminal import F

assert __debug__
G, U = F(".993612"), F(".64")
m = [2 * ((i + 136) % 256 // 16) - 15 for i in range(256)]
amp = [F(x, 1000) for x in (0, 2578, 1305, 881, 669, 541, 457, 396)]


def packed():
    for j in range(512):
        a = [0] * 128
        for i in range(128):
            lo, hi = cos_range(4 * i - j)
            assert hi - lo <= P // 1000000000
            b = 4 * (i % 16)
            h = i // 16 % 4
            if h == 0:
                a[b + 64 * (i // 64)] += lo
            elif i < 64:
                a[b + h] += lo
                a[b + 68 - h] += lo
            else:
                a[b + 64 + h] += lo
                a[b + 4 - h] -= lo
        assert F(sum(map(abs, a)), P) + F(256, 10**9) + F(170 * 22, 7 * 1024) < 114


def verify():
    f = [abs_hat(m, k) / 2 for k in range(256)]
    b = [abs_hat([t * t for t in m], k) / 4 for k in range(256)]
    assert sum(f) < 28 and sum(b) < 79
    assert f[1] < F("2.547") and f[128] < F(1, 10**9)
    for i in range(1, 8):
        assert f[i] + f[128 + i] < amp[i] and f[i + 128] < F(".032")
    assert b[0] <= F("21.250000001")
    assert b[129] < F(".158") and b[2] + b[130] < F("3.16")
    assert 16 * F("2.547") * F(".032") / 15**5 < F(".001")
    assert 170 * F(5, 8) * 28 * (F(1, 15**5) + G ** (155 * 16) + U**155) < F(".006")
    assert 2 * F(5, 8) ** 2 * 22 * 112 == 1925
    d2 = 6 * F(5, 8) ** 2 + F("1.05") ** 2 + 4 + F(".53") ** 2
    t = F(21, 4) / 10**6 / d2
    assert 2 * 1925 * t < F(".32")
    assert 128 * 224 < 170**2
    for j in range(512):
        for r in range(3):
            cells = [(512 * i + j) // 3 for i in range(6) if (512 * i + j) % 3 == r]
            assert len(cells) == 2 and all((3 * k + r) % 512 == j for k in cells)
            assert cells[0] + 512 == cells[1]


if __name__ == "__main__":
    packed()
    verify()
    print("ok")
