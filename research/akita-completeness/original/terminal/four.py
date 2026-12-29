from law import F, Q, ceil, comb, exp, log, log2, rec, rr, sqrt_up

assert __debug__


def cells(r, axis, z, wide=False):
    if r == 7:
        return tuple(
            int(j < 180)
            for j in (
                sorted(range(256), key=lambda v: int(format(v, "08b")[::-1], 2))
                if axis == -1
                else range(256)
            )
            if axis == -1 or (j >> axis) & 1 == z
        )
    a, b = (96, 128) if axis == 7 and z == 0 else (128, 244)
    start = 1108 + 7 * ((r * 256 + a - 1108 + 6) // 7)
    end = 1108 + 7 * ((r * 256 + b - 1108) // 7)
    if wide and a == 96:
        start = 1108 + 7 * ((r * 256 + 84 - 1108 + 6) // 7)
        end = 1108 + 7 * ((r * 256 + 134 - 1108) // 7)
    assert 1108 <= start <= end <= 1780
    if axis in (-1, 7) and z == 0:
        print("protected", r, a, start, end)
    return tuple(
        int(start <= r * 256 + j < end and (r * 256 + j - 1108) % 7 < 5)
        for j in (range(128) if a == 96 and wide else range(a, 256 if a == 128 else b))
        if axis == -1 or (j >> axis) & 1 == z
    )


def bound(r, i=-1, z=0, wide=False):
    pat = cells(r, i, z, wide)
    assert len(pat) & (len(pat) - 1) == 0
    return (Q - 1) * F(Q - 1, Q - 2) ** 8 * rec(pat, 1, 4 if r == 7 else 16)


if __name__ == "__main__":
    for r in range(4, 8):
        reg = bound(r)
        deg = [bound(r, i, z) for i in range(8) for z in range(2)]
        print(r, -log2(reg), *[round(-log2(v), 2) for v in deg])


def fourcheck():
    assert (F(1, 32) + F(31, 32 * 32)) ** 4 < F(1, 2**16)
    for r in range(4, 8):
        assert bound(r) < F(1, 2**170)
        assert max(bound(r, i, z) for i in range(8) for z in range(2)) < F(1, 2**38)
    assert 128 * 2**12 * (F(1, 2**170) + F(16, Q * 2**38)) + comb(8, 2) * F(
        4, Q**2
    ) < F(1, 2**142)


def safe_image(t, hi):
    def avg(seq):
        return sum(exp(t * j * j, hi) for j in seq) / len(seq)

    raw = avg(range(-32, 32)) ** 5 * avg([0, 1, 1, 2])
    return F(ceil(raw * 10**32) if hi else int(raw * 10**32), 10**32)


def standalone(n, other, step, threshold):
    s = F(step, 10**6)
    factor = 1
    for w, c in ((1, 32), (2, 96)):
        factor *= safe_image(w * s, True) ** c
        assert (
            rr * safe_image(2 * w * s, True) / safe_image(w * s, False) ** 2
        ) ** 8 < 9**2
    err = sqrt_up(F(3 * 16 * n, 2**12)) * 9
    charge = (
        rr ** (128 * (n + other + 96) + 768) * factor ** (n + other) * exp(err, True)
    )
    val = F(1, 2**142) + charge / exp(s * threshold, False)
    assert val < F(1, 2**138)
    print("standalone", n, other, step, threshold, float(val * 2**138))


if __name__ == "__main__":
    fourcheck()
    for n, k in [(2, 1065000), (3, 1500000), (4, 1935000)]:
        standalone(n, 0, 500, k)
        standalone(n, 56, 128, [0, 0, 23710000, 24100000, 24500000][n])


def pair_cost():
    s = F(80, 10**6)
    m = safe_image(s, False) ** 32 * safe_image(2 * s, False) ** 96
    h = safe_image(3 * s, True) ** 32 * safe_image(6 * s, True) ** 96
    for i in [1, 2, 3, 6]:
        assert (
            rr * safe_image(2 * i * s, True) / safe_image(i * s, False) ** 2
        ) ** 8 < 9
    cost = sqrt_up(F(3, 2**12) * (16 + F(48, 9))) * 3
    assert cost < F(".38")
    assert rr**768 < exp(F(".00002"), False)
    print("extra mgf", log(h) - 3 * log(m), float(cost))
    u = 1700000
    a = F(1554 + 1540 + 1512, 300)
    b = F(1414 + 1428 + 1372, 300)
    allowance = F("3.88") + F(".38") + F(".00002") + F("11")
    print("U, extra", u, float(s * u) - 4 * log(m), float(a), float(b))
    assert h < m**3 * exp(F("3.88"), False)
    assert exp(s * u, True) < m**4 * exp(F("11"), False)
    val = (
        F(1, 2**142)
        + 1 / exp(96 + a - allowance, False)
        + 1 / (Q * exp(96 + b - allowance, False))
    )
    print("fraction of budget", float(val * 2**138))
    assert val < F(1, 2**138)


if __name__ == "__main__":
    pair_cost()
