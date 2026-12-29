from law import F, Q, exp, image, log, log2, rec, rr, sqrt_up

assert __debug__


def layout(c):
    a = 4 + (c - 4 + 2) % 3
    b = 4 + (c - 4 + 1) % 3
    assert (a * 128 - c * 128) % 6 == 4 and (b * 128 - c * 128) % 6 == 2
    starts = list(range(64 + (-(c * 128 + 64 - 560)) % 6, 128 - 5, 6))
    assert len(starts) == 10
    main = {j + k for j in starts for k in range(6)}
    late = {j + k for j in starts for k in range(3)}
    order = sorted(range(128), key=lambda j: (j in late, (j - 4) % 128))

    def donor(j):
        if j in late:
            return c * 128 + j
        if j in main:
            return a * 128 + j
        return 640 + j if j % 6 != 3 else 768 + j

    sources = {donor(j) for j in order}
    assert len(sources) == 128
    x = {128 * a + j + k for j in starts for k in (0, 2)} - {128 * a + starts[-1] + 2}
    y = {128 * b + j + k for j in starts for k in (0, 1)}
    assert all((i - 560) % 6 in (0, 4) for i in x)
    assert all((i - 560) % 6 in (2, 3) for i in y)
    assert not (x | y) & sources
    for j in order:
        i = donor(j)
        k = (i - 560) % 6
        h = i + 5 - k
        assert 560 <= i < 896 and k < 5
        if j in late:
            assert h // 128 == c and not {h - 1, h - 2} & sources
            assert h % 128 not in late
        elif j == 3:
            assert i == 771 and not {772, 773, 774} & sources
        else:
            assert order.index(j) < order.index(h % 128), (c, j, i, h)
    for i in x:
        h = i + 5 - (i - 560) % 6
        assert h // 128 == a and h % 128 in late
    for i in y:
        h = i + 5 - (i - 560) % 6
        assert h // 128 == b and h % 128 not in late
    assert all(128 * c + j + k not in x | y for j in starts for k in (3, 4))
    assert not set(range(770, 776)) & (x | y)
    for group in (x, y):
        pattern = tuple(int(any(i % 128 == j for i in group)) for j in range(64, 128))
        score = (Q - 1) * F(Q - 1, Q - 2) ** 6 * rec(pattern, 1, 17)
        print(c, a, b, starts[0], len(group), -log2(score))
        assert score < F(1, 2**79)


if __name__ == "__main__":
    assert F(3, 64) ** 4 < F(1, 2**17)
    for i in (4, 5, 6):
        layout(i)


def budget():
    assert 13 * F(1, Q) + 6 * 2**24 * F(1, 2**79) < F(1, 2**52)
    assert 16 * 2 * 2 * sqrt_up(F(3, 2**24)) < F(".03")
    assert 1 + F(1, 4 * 64**3) < 1 + F(1, 256)
    assert (1 + F(1, 4 * 64**3)) ** 128 * (1 + F(1, 4 * 64**2)) ** (10 * 128) < exp(
        F(".079"), False
    )
    assert (1 + F(1, 256)) ** (2 * 128) > exp(F(".99"), True)
    assert F(4096, 40) < exp(F("4.63"), False)
    s = F(103, 10**6)
    u = 1580000
    base = image(s, False) ** 32 * image(2 * s, False) ** 96
    ratio = image(s * F(3, 2), True) ** 32 * image(s * 3, True) ** 96
    print(
        "pair tilt cost",
        2 * log(ratio) - 3 * log(base),
        "U",
        float(s * u) - 4 * log(base),
    )
    for k in [F(3, 2), F(3)]:
        assert (rr * image(2 * k * s, True) / image(k * s, False) ** 2) ** 8 < 4
    assert ratio**2 < base**3 * exp(F("1.62"), False)
    assert exp(s * u, True) < base**4 * exp(F(".85"), False)
    main = (
        F(96)
        + F(2101, 300)
        - F("4.63")
        - F(".85")
        - F(39, 40) * (F(".079") - F(".33") + F("1.62") + F(".03"))
        - F(1, 40) * (F("6.5") + F(".19"))
    )
    bad = F(96) + 7 - F("4.63") - F(".85") - F("6.5") - F(".19")
    fail = (
        F(1, 2**146)
        + 1 / exp(main, False)
        + F(1, 2**52) / exp(bad, False)
        + F(1, Q) / exp(F(65), False)
    )
    print(float(main), float(bad), float(fail * 2**138))
    assert fail < F(1, 2**138)


if __name__ == "__main__":
    budget()


def threshold():
    for price, u in [(4096, 1580000), (40, 1624000)]:
        s = F(103, 10**6)
        t = F(60, 10**6)
        assert exp(s * u, True) * price < 40 * (
            image(s, False) ** 32 * image(2 * s, False) ** 96
        ) ** 4 * exp(F("5.48"), False)
        assert exp(t * u, True) * price < 40 * (
            image(t, False) ** 32 * image(2 * t, False) ** 96
        ) ** 4 * exp(8, False)
        print(price, u)


if __name__ == "__main__":
    threshold()
