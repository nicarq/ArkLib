from fractions import Fraction as F
from math import ceil, factorial, log

from sharper import etacheck, upper_sqrt

from terminal import Q, density, explow, expup, image, mgf, mul, powup, product, wrap


def split(face, degen):
    if degen:
        start, end = [(560, 578), (686, 704), (812, 836)][face - 4]
        cut = start - 128 * face
    else:
        start, end = [(578, 638), (704, 764), (836, 896)][face - 4]
        cut = 64
    assert (start - 560) % 6 == (end - 560) % 6 == 0
    assert all(i // 128 == face and i % 128 >= cut for i in range(start, end))
    shift = 4 if face == 4 else 0

    def pos(i):
        return (i - shift) % 128

    dmap = []
    skip = []
    for j in range(128):
        i = 640 + j if j % 6 != 3 else 768 + j
        if face != 4 and j == 2:
            i = 770
        if face != 4 and j >= cut:
            if j >= 48 and j % 6 != 5:
                i = 512 + j
            else:
                i = (6 if face == 5 else 5) * 128 + j
        if face == 6 and j == 45 and degen:
            skip.append(j)
            continue
        k = (i - 560) % 6
        assert i % 128 == j and 560 <= i < 896 and k < 5
        assert not (start <= i < end)
        assert pos(j) < pos(cut) or i // 128 != face
        if face == 4:
            if j == 3:
                assert i == 771
            else:
                assert pos(i) < pos(i + 5 - k)
            assert not (772 <= i <= 775)
        else:
            if i == 765:
                assert i + 5 - k == 769 and face == 6
            elif i in [638, 639]:
                assert i + 5 - k == 643
            else:
                assert pos(i) < pos(i + 5 - k)
            assert i != 642 and not (766 <= i <= 768)
        dmap.append(i)
    assert all(i not in dmap for i in range(start, end))
    counts = []
    for j in range(128):
        n = 0
        for r in range(4, 7):
            i = r * 128 + j
            if i < 560 or (i - 560) % 6 == 5 or start <= i < end:
                continue
            if pos(j) >= pos(cut) and r == face:
                continue
            k = (i - 560) % 6
            if pos(i) >= pos(i + 5 - k):
                continue
            n += 1
        counts.append(n)
    print("split", face, cut, start, end, skip, [counts.count(k) for k in range(4)])
    return (
        counts,
        len(skip),
        wrap if face == 4 else F(257, 256) * (wrap if face == 6 else 1),
    )


def evalsplit(face, degen, st, slack):
    counts, skip, fee = split(face, degen)
    s = F(st, 10**6)
    h = F(1, 16)
    k = F(1, 40)
    t = (1 + (1 + 1 / h) / 4096) * s / (1 - k)
    eta = F(1, 5000)
    assert 1024 * 2 * t < F(1, 4)
    assert 4 * F(1, 4) ** 20 / factorial(20) < F(1, 10**24)
    etacheck(t, eta)
    etacheck(2 * t, eta)
    correction = (1 + eta) ** 48 - 48 * eta + 48 * eta**2
    col = product(
        [
            powup(mgf(t, range(-32, 32)), 32),
            powup(mgf(2 * t, range(-32, 32)), 96),
            ceil(Q * correction),
        ]
    )
    res = powup(col, 128 - skip)
    res = mul(res, ceil(Q * fee**128))
    if skip:
        res = mul(res, powup(expup(t * 1024), 224 * skip))
    carry = 2 * (1 + h) * 1457283367 / 4096
    l = (1 + h) * s / (4096 * k)
    err = F(Q, explow(F(314, 3200) ** 2 / (4 * l * 124)))
    lt = Q
    for d in range(1, 4):
        x = 1 + 2 * l * F(4095, 12) * 339 * d
        val = upper_sqrt(1 / x) / x**2 + 256 * d * err
        lt = mul(lt, powup(ceil(Q * val), counts.count(d)))
    main = mul(powup(res, 39), lt)
    factors = [40 * Q, powup(ceil(Q * density), 128 * (112 + 7))]
    for w, c in [(1, 32), (2, 96)]:
        factors += [powup(image(s * w), 63 * c)]
    lhs = mul(main, powup(product(factors), 40))
    exponent = 40 * (s * (36624205 - carry) - F(slack))
    rhs = explow(exponent)
    print(
        "log slack after e^-96",
        (log(rhs) - log(lhs)) / 40 + float(slack) - 96,
        "res",
        log(main // Q) / 40 + float(s * carry),
    )
    assert lhs < rhs


if __name__ == "__main__":
    assert __debug__
    for st, slacks in [
        (102, ["7.22", "6.72", "6.68"]),
        (103, ["7.35", "6.85", "6.81"]),
        (104, ["7.45", "6.96", "6.92"]),
        (108, ["7.70", "7.20", "7.16"]),
    ]:
        for face, cost in enumerate(slacks, 4):
            evalsplit(face, False, st, F(96) + F(cost))
    for face, cost in enumerate(["81.57", "81.07", "71.89"], 4):
        evalsplit(face, True, 60, cost)
