from kernel5 import F, ceil, p

assert __debug__


def low(t):
    x = F(314, 100) * t
    return x - x**3 / 6 + x**5 / 120 - x**7 / 5040


def sinc(t):
    if not t:
        return 1
    x = abs(t - round(t)) * F(22, 7)
    return (x - x**3 / 6 + x**5 / 120) / (F("3.14") * abs(t))


def alias(a, b, N=1000, peak=False):
    A = 0
    for h in range(33):
        d = F(p * h, 64) - round(F(p * h, 64))
        if not h:
            if not peak:
                continue
            v = F(1, 8)
        elif peak:
            t = F(8 * h, 64)
            y = abs(t - round(t)) * F(22, 7)
            upper = y - y**3 / 6 + y**5 / 120
            v = upper**2 / (512 * low(F(h, 64)) ** 2)
        else:
            v = F(1, 2) / low(F(h, 64)) ** 2
        w = sum(
            ceil(a * sinc((n + d) * a) * sinc((n + d) * b) * 10**7)
            for n in range(-N, N + 1)
        )
        cost = F(w, 10**7) + F(2, 9 * (N - 1) * b)
        A += v * cost * (1 if h in [0, 32] else 2)
    if peak:
        return 1024 * A - 1024 * F(13, 80)
    return A + 512


def high(j, C):
    n = 64**j
    s = 0
    for r in range(1, 64):
        t = F(r, 64)
        L = 1 + F(694, 1000) * (6 * j - 1)
        base = (1 + C * min(1, F(312) * t / n)) / t
        cost = (base + L + C * F("6.1")) / F("3.14") + (1 + C) * (F(1, 8) + F(1, n))
        s += cost / low(min(t, 1 - t))
    return s


def run():
    a = alias(1, F(1, 125))
    b = alias(1, F(2, 25), 200)
    c = alias(F(13, 10), F(3, 10), 150, True)
    print("low envelopes", float(a), float(b), float(c))
    assert a + 6 < 3000 and b + 6 < 2150 and c + 101 < 1650
    assert alias(1, F(1, 50), 500) + 6 < 2620
    assert F(2048, 3) + 32 * F(".52") + 6 < 715
    assert abs(F(".52") - F(545259, 2**20)) < F(1, 2**20)
    assert F(1, 16) + F(68 * 2, 2**20) < F(1, 15)
    x = F("3.14")
    s = sum(
        (1 / (n - F(1, 2)) + F(1, n)) * min(1, 1 / (F(".16") * x * (n - F(1, 2))))
        for n in range(1, 101)
    )
    assert (s + F(2, 99) / (F(".16") * x)) / x < 2
    for j, A in [(2, 2020), (4, 2480)]:
        v = high(j, 2)
        print("high", j, float(v), float(high(j, 15)))
        assert v + 32 + 6 < A
        assert high(j, 15) < 12000
    assert F(683) * 16 < 12000


if __name__ == "__main__":
    run()
