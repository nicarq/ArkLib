from math import ceil

from tail3 import F, p

assert __debug__


def smooth():
    a = []
    k = []
    for j in range(1, 5):
        n = 64**j
        k.append(round(F(p, n * 64)))
        a.append(32 * abs(k[-1] - F(p, n * 64)) + F(32 * (n - 1), 63 * n))
    assert k == [1048576, 16384, 256, 4]
    assert max(a) < F(13, 10)
    assert (
        4 + F(683, 2) + F(512, 20) + sum(F(1024, 3) + 32 * t + t * t for t in a) + 1
        < 1830
    )
    assert sum(F(2048, 3) + 32 * t for t in a) < 2821
    assert 2821 + 683 + 512 < 4050
    assert F(2048 + 128 * F(13, 10)) / F(314, 100) ** 2 < 225
    assert 4 * F(225, p - 1) < F(1, 1000000)
    assert 2 * F(225**2, 3 * 31**3) < F(107, 100) ** 2
    v = [
        F(4096**2, 80) + 32768 * x + F(4096, 3) * x * x - (F(1024, 3) + 32 * x) ** 2
        for x in a
    ]
    assert sum(v) < 404336 and max(v) < 329**2
    hi = sum(v) + 4 + 12 * 2 * 329 * F(11, 10)
    assert hi < 414000
    assert sum((F(i * i) - F(683, 2)) ** 2 for i in range(-32, 32)) / 64 < 93600
    assert 93600 + F(128 * 683**2, p) < 306**2
    assert 512**2 * (F(1, 30) + F(2, p)) < 94**2
    assert 31 * k[0] + 10**6 < F(p, 64)
    assert F(683 * 20, 9 * 999999) < F(1, 500)
    assert F(512, 20) + F(1, 10**5) < 26
    assert F(512 * 20, 256**2 * 9) + F(1, 10**5) < F(2, 100)
    x = sum([F(26) * 700] + [F(2, 100) * 725] * 3)
    cross = x + 4 * (F(329, 500) + F(11, 10) * 400)
    assert F(512 * 40, 9 * 999999) < F(3, 1000)
    assert (
        hi + 306**2 + 94**2 + 2 * (F(94, 500) + 306 * F(3, 1000)) + 2 * cross < 560000
    )

    def sinlow(t):
        x = t * F(314, 100)
        return x - x**3 / 6 + x**5 / 120 - x**7 / 5040

    def sinc(t):
        if not t:
            return 1
        x = abs(t - round(t)) * F(22, 7)
        return (x - x**3 / 6 + x**5 / 120) / (F(314, 100) * abs(t))

    w = F(0)
    for h in range(1, 64):
        d = F(p * h, 64) - round(F(p * h, 64))
        v = 1 / (2 * sinlow(F(min(h, 64 - h), 64)) ** 2)
        a0 = sum(
            ceil(sinc(i + d) * sinc((i + d) / 10) * 10**8) for i in range(-100, 101)
        )
        w += v * (F(a0, 10**8) + F(20, 9 * 99))
    print("Wiener", float(w + 2821 + 512))
    assert w + 2821 + 512 < 4900


if __name__ == "__main__":
    smooth()
