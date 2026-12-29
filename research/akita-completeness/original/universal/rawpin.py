from suffix import window

assert __debug__
D = 2048
a = 6652
d = 94000
limit = 10850
for i in range(66, 109):
    C = window(i) | set(range(16, 32))
    x = (256 * i - 16768) * 8
    assert all(
        (x + 8 * c) // 11 * 11 >= x and ((x + 8 * c + 7) // 11 + 1) * 11 <= x + D
        for c in C
    )
    assert C.isdisjoint({218, 219, 2 * i, 2 * i + 1} | set(range(129, 141)))
    assert len(C) - 109 >= 113 and (i != 66 or len(C) - 67 == 157)
    assert len(C & set(range(88, 216))) <= 116
    assert len(C & set(range(16, 224))) <= 194
    assert max(sum((x + 8 * c + j) % 11 == 10 for c in C) for j in range(8)) <= 22


def signmargin(t, p):
    R = p * (1024 + t) - a - d
    return 2 * R + 955 * max(0, R - (p + 109) * t) // 1000 - 32 * (1024 + 2 * t)


def raw(r, logchoices):
    return 2 * (113 * r - a - d) - 32 * logchoices


assert min(signmargin(0, 113), raw(2048, 2048)) >= limit


def hh(R, t):
    return max(2 * R, (8 * R - 44 * t) // 3) - 32 * (2 * t - 1)


def ordinary(t):
    k = 8 // ((t + 255) // 256) if t <= 1024 else 1
    return hh(
        max(
            115 * t - d // k,
            115 * 512 - d // 4 if t >= 512 else 0,
            115 * 1024 - d // 2 if t >= 1024 else 0,
        )
        - a,
        t,
    )


def matched(t):
    k = 8 // ((t + 255) // 256)
    return hh(max(157 * t - d // k, 157 * 256 - d // 8 if t >= 256 else 0) - a, t)


def mismatch(t):
    return min(signmargin(t, 113), raw(2048 - t, 2048 + 2 * t - 1))


assert 33**1000 * 2**2955 <= 256**1000
assert 2048 * 44 * 16 * 4 < 2**50


def certify(size, bits, show=True):
    global d
    d = size
    goal = bits + 50
    rows = []
    assert min(signmargin(0, 113), raw(2048, 2048)) >= goal
    for t in range(1, 2049):
        if t >= 1024:
            assert signmargin(t - 1024, 115) >= goal
        if ordinary(t) >= goal:
            continue
        assert t < 1024 and mismatch(t) >= goal, (t, mismatch(t))
        if t >= 230:
            assert matched(t) >= goal, (t, matched(t))
        rows.append(t)
    if show:
        print(
            d,
            bits,
            max(rows),
            signmargin(0, 113),
            min(map(mismatch, rows)),
            min(matched(t) for t in rows if t >= 230),
        )


certify(94000, 10800)
for t in range(13, 45):
    certify(52000 + 928 * t, 9050 + 128 * t + 16, t in (13, 40, 42, 43, 44))
certify(76007, 34000)
certify(88828, 21500)
d = 82688
print("raw", d, signmargin(0, 113), raw(2048, 2048))
assert min(signmargin(0, 113), raw(2048, 2048)) >= 42050
assert min(2955 * (46 * 1024 - a) // 1000 - 32768, 2 * (46 * 2048 - a) - 65536) >= 80050
a = 17651
certify(65000, 9300)
