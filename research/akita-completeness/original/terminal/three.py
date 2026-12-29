from law import F, Q, cache, ceil, comb, exp, log, log2, rec, rr, small, sqrt_up

assert __debug__


@cache
def g(t, up):
    def avg(vals):
        a = sum(small(t * x * x)[up] for x in vals) / len(vals)
        return F(ceil(a * 10**24) if up else int(a * 10**24), 10**24)

    return avg(range(-16, 16)) ** 6 * avg((0, 1, 1, 2))


def design(b, i=-1, z=0):
    rows = (6, 7, 8) if b == 0 else (9, 10, 11)
    start = 256 if b == 0 else 0
    n = 64
    if i >= 6 and (start >> i) & 1 != z:
        if i == 8 and b == 0:
            start, n = 240, 16
        else:
            start ^= 1 << i
    late = [j for j in range(start, start + n) if i == -1 or (j >> i) & 1 == z]
    if any(512 * 11 + j >= 5712 for j in late) and b == 1:
        rows = (9, 10)
    for j in late:
        donors = [r for r in range(6, 12) if 3312 <= 512 * r + j < 5712]
        assert set(rows) <= set(donors)
        assert len(donors) - len(rows) >= 2
    assert n in (16, 64) and start % n == 0
    return rows, late


def designcheck():
    acc = F(4 * comb(9, 2), Q**2)
    for i in range(-1, 9):
        for z in range(1 if i == -1 else 2):
            for b in (0, 1):
                rows, late = design(b, i, z)
                N = len(late)
                assert N in (16, 32, 64)
                score = (Q - 1) * F(Q - 1, Q - 2) ** 9 * rec((1,) * N, 1, 16)
                assert score < F(1, 2 ** (189 if i == -1 else 62))
                acc += 32 * len(rows) * 2**16 * score / (1 if i == -1 else Q)
    print("endpoint error exponent", -log2(acc))
    assert acc < F(1, 2**162)


def opening3(step, u=740000):
    s = F(step, 10**6)
    m = g(s, False) ** 32 * g(2 * s, False) ** 96
    h = g(2 * s, True) ** 32 * g(4 * s, True) ** 96
    for w in (1, 2):
        assert (rr * g(4 * w * s, True) / g(2 * w * s, False) ** 2) ** 8 < 9
    err = F(3, 2) * sqrt_up(F(96 * 3, 2**16))
    assert err < F("0.10")
    numer = exp(s * u, True) * h**3
    extra = F(ceil(100 * (log(numer) - 12 * log(m))), 100)
    assert numer < m**12 * exp(extra, False)
    assert F(3, Q) * exp(s * 344960, True) < F(1, 100) * m
    print(step, u, float(extra + F(".11")))
    return extra + F(".11")


if __name__ == "__main__":
    designcheck()
    for t in [
        95,
        100,
        105,
        110,
        115,
        120,
        125,
        130,
        140,
        150,
        160,
        168,
        170,
        180,
        190,
        200,
        210,
        220,
        240,
        250,
        260,
        280,
        300,
        320,
        340,
        360,
    ]:
        opening3(t)
if __name__ == "__main__":
    for u in [705000, 710000, 725000, 740000, 755000]:
        opening3(200, u)
