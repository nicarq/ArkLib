from fractions import Fraction as F
from math import comb

import cubes

import powers

q = 2**32 - 99
Q = q**4
P = F(63, 100) * 2**22


def exponent(x):
    assert 0 < x < 1
    m = (x.denominator // x.numerator).bit_length() - 1
    if x * 2**m == 1:
        m -= 1
    assert x * 2**m < 1 <= x * 2 ** (m + 1)
    return m


def b0(delta, k):
    n = 1408 - 34 - 11 * k
    s = 2 * n - (2048 - delta)
    single = delta - 2 * k
    d = 2047 + 511
    r = 4 * s - 511 - (2047 + 255 * n) // 256
    t = (8 * s - d) // 2
    assert 0 < r <= t and 2 * t <= 8 * s - d
    assert 256 * r >= 1024 * s - (2047 + 255 * n) - 511 * 256 > 256 * (r - 1)
    projective = (q**8 - 1) // (q - 1)
    single_cost = P ** (4 * single)
    common = 2 * projective * single_cost * (F(1, 4**r) + F(q + 1, 4**t))
    split = F(4 * q**16, 4 ** (8 * s - d)) * single_cost
    ratio = F(q**16, 4 ** (4 * s)) * single_cost
    assert 0 < ratio < 1
    higher = 4 * 4**d * ratio**2 / (1 - ratio)
    return common, split, higher


def substitution():
    assert q % 8 == 5
    assert F(q, q - 1) ** 8 < 2
    assert 2 * 1024 * 2048 * 99 < q
    losses = []
    print(
        "block 29, deficit cap, negative binary exponents for common, split, higher, total"
    )
    for delta in range(21):
        losses.extend(b0(delta, k) for k in range(delta // 2 + 1))
        if delta in (5, 8, 12, 14, 15, 16, 17, 18, 19, 20):
            print(
                delta,
                *(exponent(max(a)) for a in zip(*losses)),
                exponent(max(map(sum, losses))),
            )
    assert len(losses) == 121
    assert exponent(max(map(sum, losses))) >= 54


def prefix(t, arbitrary):
    m = min(31, t) if arbitrary else 0
    return F(max(comb(127 - t, 31 - h) * 2 ** (31 - h) for h in range(m + 1)), 2**129)


def moment(x, arbitrary):
    return 1 + sum(
        (x**j - x ** (j - 1)) * prefix(14 + j, arbitrary) for j in range(1, 113)
    )


def masks():
    assert comb(126, 31) < 2**98 < comb(127, 31) < comb(128, 31) < 2**99
    x, y = F(7, 5), F(31, 20)
    excluded = moment(x, False) ** 43 / x**76
    anchors = 43 * moment(y, True) ** 42 / y**671
    assert exponent(excluded) >= 29 and exponent(anchors) >= 374
    avg = F(42 * 75 + 43 * 670, 43 * 42)
    assert avg <= 18
    print(
        "one-draw exclusion and two-mask anchor exponents, average loss",
        exponent(excluded),
        exponent(anchors),
        avg,
    )
    z = F(7, 100)
    b = (1 + 2 * z) / 3
    T = 3 / (1 - z)
    assert b == F(19, 50) and b**30 > z**11
    assert T > 1 and 3 * (z + 1 / T) == 1 + 2 * z
    failure = 20 * 3**645 * T**251 * (1 + 2 * z) ** 4816 / z**734 / 2 ** (43 * 129)
    assert exponent(failure) >= 369
    assert exponent(8 * failure) >= 366
    print(
        "weighted distance, single table-array and eight-array exponents",
        734,
        exponent(failure),
        exponent(8 * failure),
    )


def frequencies():
    weight = F(101, 10)
    price = F(65, 1000)
    assert price / weight == F(13, 2020)
    copies = 4 * 43 * 42
    assert copies == 7224 and copies == 86 * 84
    rate = F(132, 86)
    assert rate * copies / 84 == 132
    rank = 2 * (224 - 18)
    assert rank == 412
    print("deficit, removed factors, extracted bits, early sum exponent")
    for delta in (5, 8, 12, 15, 19, 20):
        erased = 18 * (3322 + 1024 * delta)
        e = price / weight * erased
        d = 4 * 734 - F(11, 30) * e
        x = (weight - rate) * d - rate * e
        bits = x.numerator // x.denominator
        loss = F(2) ** (128 * (504 - rank) - bits) * F(17, 16) ** 504
        print(delta, erased, bits, exponent(loss))
        assert bits >= 12255 and exponent(loss) >= 434
    assert F(6, Q) < F(1, 2**120)
    assert F(1, (Q - 2) ** 3) < F(1, 2**383)
    assert F(1, q**20) < F(1, 2**630)
    total = sum(F(1, 2**v) for v in (630, 383, 374, 366, 434))
    print("fourth-power and bias exponents", exponent(total), exponent(total) // 4)
    assert total < F(1, 2**364)


def stricter_masks():
    x, y = F(7, 5), F(31, 20)
    excluded = moment(x, False) ** 43 / x**101
    anchors = 43 * moment(y, True) ** 42 / y**701
    assert exponent(excluded) >= 41 and exponent(anchors) >= 393
    assert 42 * 100 + 43 * 700 <= 43 * 42 * 19
    print(
        "single exclusion, pair failure, mean rank",
        exponent(excluded),
        exponent(anchors),
        224 - 19,
    )
    z = F(7, 100)
    raw = (
        8
        * 20
        * 3**645
        * (3 / (1 - z)) ** 251
        * (1 + 2 * z) ** 4816
        / z**728
        / 2 ** (129 * 43)
    )
    print("distance, all eight failures", 728, exponent(raw))
    assert exponent(raw) >= 389


def intervals(w, c, target):
    tables = cubes.layout()
    count = 0
    for p in range(8, 46):
        base, high = powers.moment(p, tables)
        start = count
        while c * count < w:
            estimate = F(56, Q) + base * cubes.power(count * high)
            if estimate * 2 ** (target + 16) * cubes.power((w - c * count) * p) >= 1:
                break
            count += 1
        if count > start:
            print(p, start, count - 1)
        if c * count >= w:
            return
    raise ArithmeticError((count, w, c, target))


def bound(delta, w, c, target):
    print("point power, first erasure count, last erasure count")
    intervals(w, c, target)
    e = 18 * (3322 + 1024 * delta) * F(c, w)
    t = F(132, 86)
    d = 4 * 728 - F(11, 30) * e
    bits = int((F(w, 1000) - t) * d - t * e)
    residual = F(2) ** (128 * (504 - 410) - bits) * F(17, 16) ** 504
    total = sum(F(1, 2**j) for j in (630, 383, 393, 389)) + residual
    print(
        "cap, millibits, loss, point exponent, extracted bits, residual exponent, bias exponent"
    )
    print(delta, w, c, target, bits, exponent(residual), exponent(total) // 4)
    assert total < F(1, 2**380)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    powers.products()
    substitution()
    masks()
    frequencies()
    stricter_masks()
    for arguments in [
        (8, 7600, 50, 41),
        (12, 8400, 55, 34),
        (15, 9100, 59, 29),
        (19, 10100, 65, 21),
    ]:
        bound(*arguments)
