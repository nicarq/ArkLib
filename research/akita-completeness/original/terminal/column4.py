from fractions import Fraction as F

from e4 import bigexp

from terminal import Q, explow

assert __debug__


def cells(j):
    return [(r, (512 * r + j) // 3, (512 * r + j) % 3) for r in range(6)]


def check():
    for j in range(512):
        t = cells(j)
        assert len({k for _, k, _ in t}) == 6
        assert sorted(p for _, _, p in t) == [0, 0, 1, 1, 2, 2]
    for k in range(1024):
        assert len({(3 * k + i) % 512 for i in range(3)}) == 3
    assert all(
        240 <= 3 * k % 512 <= 509 for k in list(range(80, 168)) + list(range(592, 680))
    )


def ret(T, L, K):
    tau = F(85, 4)
    t = F(T, 10**9)
    c = 1 / (1 - 12 * t * tau * 4 * 31**2)
    amp = t * tau * 12152 * (1 + 6 * t * tau * 4 * 31**2 * c)
    assert c < F("1.119") and F(bigexp(amp * 112), Q) * F("1.015") < F(
        explow(F("3.34")), Q
    )
    u = F(18, 5) * t
    D = 8 * L
    v = u * F(22)
    C = 1 / (1 - 2 * v * D)
    P = F(22) * 12152 * 2 * (1 + v * D * C)
    w = u * C
    d = 4 * L * 2 * K * tau / 65536
    tr = 12152 * 2 * K * tau / 65536
    b2 = 4 * L * 128 * F(255, 512) ** 2
    for i in range(2):
        assert 12 * w * d < 1
        R = 1 / (1 - 12 * w * d)
        P += (w / u) * (F(3, 2) * b2 + 3 * tr * R)
        w *= 1 + 4 * w * (b2 + d * R)
    print(
        T,
        L,
        K,
        "opening",
        round(float(112 * amp), 4),
        round(float(c), 5),
        "low and high",
        round(float((400 + 112 * c) * t * P), 4),
        "inflation",
        round(float(w / u), 5),
    )


if __name__ == "__main__":
    check()
    for T in [97, 108]:
        for L, K in [(150, 700), (200, 1000), (300, 1500), (961, 14 * 961)]:
            ret(T, L, K)
