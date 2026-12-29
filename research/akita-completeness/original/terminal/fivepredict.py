import linear4
from earlier import abs_hat

from terminal import F

assert __debug__

G, g, U = map(F, [".993612", ".99348", ".64"])
f = [
    F(15, 16) * (((i + 8) % 16) - F(15, 2))
    + F(15, 256) * (((i + 136) % 256) - F(255, 2))
    for i in range(256)
]
amp = [F(x, 1000) for x in (0, 2418, 1224, 827, 628, 508, 429, 372)]


def verify():
    linear4.weights()
    fi = [abs_hat([int(u * 512) for u in f], i) / 512 for i in range(256)]
    b = [abs_hat([int(u * 512) ** 2 for u in f], i) / 512**2 for i in range(256)]
    assert sum(fi) < 41 and sum(b) < 465
    assert fi[128] < F(1, 2) and fi[1] < F("2.388")
    for i in range(1, 8):
        assert fi[i] + fi[i + 128] < amp[i]
        assert fi[i + 128] < F(".03")
    assert b[0] < 40 and b[1] + b[129] < 16 and b[2] + b[130] < F("6.3")
    h = G**155
    assert 40 + 2 * (16 * h + F("6.3") * h**4) + 465 * (h**9 + U**155) < 53
    assert 2 * sum(amp[i] * h ** (i * i) for i in range(1, 8)) + 41 * U**155 < 2
    assert max(map(abs, f)) < F("14.51")
    assert (2 * sum(amp[1:]) + 16 * F("2.388") * F(".03")) / 15**5 < F(".001")
    assert 3 * 1024 * linear4.A * 41 * (F(1, 15**5) + G ** (155 * 16) + U**155) < F(
        ".003"
    )
    assert all(t * 512 == int(t * 512) for t in f)
    assert F(2**32, 2**32 - 99) ** (45 * 2048) < F("1.01")
    exp = linear4.exp
    for cut, a, d in (
        (730000, 4, 7),
        (730000, F("4.1"), 1),
        (720000, 5, 35),
        (705000, 6, 535),
    ):
        total = exp(-99 + F(108, 10**6) * (cut - 705000)) * (
            1 + F("1.01") ** 2 * exp(a) + d
        ) + exp(-94)
        assert total < 1 / exp(92)
        print(cut, float(a), d)


if __name__ == "__main__":
    verify()
