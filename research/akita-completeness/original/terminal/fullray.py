from linear4 import exp

from terminal import F, density

assert __debug__


def check():
    o, a, h, b, w = map(F, [".079", ".28", ".62", ".1", ".24"])
    assert a + h + b == 1 and 0 < w < 1
    assert F(".006") * (2 + F(2, 16)) <= F(".013")
    d2 = 6 * F(5, 8) ** 2 + F("1.05") ** 2 + 4 + F(".53") ** 2
    t = F(21, 4) / 10**6 / d2
    rho = (1 - o) * F(510, 512)
    dO = 1 - 2 * t * F("1.05") ** 2 * 112 * F(85, 4) / o
    T = t / (rho * dO)
    d = 1 - 2 * T * 1925 / a
    s = T / (d * h)
    nu = T / (d * b)
    R = F(5, 8) * F("7.5") * 114
    G = F(".993612")
    amp = (2578, 1305, 881, 669, 541, 457, 396)
    assert sum(F(v, 500) * G ** (155 * (j + 1) ** 2) for j, v in enumerate(amp)) < 2
    rmax = R + F(5, 8) * 170 * 2 + F(".012")
    c = 1 + 2 * s * (2 * rmax) ** 2
    sigma = 2 * F(85, 4) * F(5, 8) ** 2 * 224 * 2 * 5 * 961 / 256**2
    x = 2 * nu * c * sigma / w**2
    print(float(dO), float(d), float(c), float(sigma), float(x))
    assert dO > 0 and d > 0 and x < 1
    assert all(3 * k % 512 >= 240 and 3 * k % 512 + 2 < 512 for k in range(592, 680))
    assert (1 + F(1, 2**15)) ** (5 * 32) * density ** (5 * 128) < F("1.015")
    for cut, u, m in (
        (730000, 4, 7),
        (720000, 5, 35),
        (705000, 6, 535),
        (705000, F("6.5"), 268),
    ):
        price = (
            exp(-99 + F(108, 10**6) * (cut - 705000))
            * (1 + F("1.01") ** 2 * exp(u) + m)
            + exp(-94)
            + F(1, 2**147)
        )
        assert price < 1 / exp(92)
        print(cut, u, m)


if __name__ == "__main__":
    check()
