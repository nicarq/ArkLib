from fractions import Fraction

from rich import bound, cost

from middle import entropy, words

assert __debug__


def loss(m, k=0):
    return sum(
        4
        * sum(
            32 * (words(t) + 64) - max(0, entropy(l) + 256 * (t == l) - k)
            for t in (l, l + 1)
            if t
        )
        for l in range(m)
    )


def many(a, K, m, k):
    assert 3 * min(entropy(m), 32768) > 4 * k + 171
    for q in range(2, 5):
        v = 4 * k + 171 - q // 2 * entropy(m) - q % 2 * min(32768, entropy(m))
        if v < 0 or 2 * v < (8 - q) * max(0, 5888 - k):
            continue
        if (
            m >= 2
            and 32 * (8 * a - 1024 * q) - loss(m)
            > (4 * (m - 1) - 1) * k + 12288 * (m - 1) + 171
        ):
            continue
        if 256 * a > q * 32768 + loss(m, k) + v:
            continue
        assert q == 2 or (q == 3 and m == 8)
        if m == 2:
            assert a > 320 and 4 * (5888 - k) > v
            continue
        assert m in [3, 8]
        x = 2 if m == 3 else 5
        e = min(entropy(x), 32768) - k
        assert e > 0
        w = 2 * (v // e)
        assert 8 * a > 1024 * q + 1024 * w + 1280 + 4 * sum(
            words(l) + words(l + 1) + 128 for l in range(1, x)
        )


def two(a, K, k):
    assert 2 * 5888 > 2 * K + 372
    assert K + 170 < 5887
    if 256 * a > 2 * 18432 + 1280 * 32 + 4 * (576 * 32 - 5888) + 5 * k + 125611:
        return
    assert a <= 1101
    assert cost(320) * 2 + 450 < 5888
    assert 2 * 5888 > 3 * cost(640) + 397


def three(a, K, k, hot):
    if 256 * a <= 2 * 18432 + loss(2) + 5 * k + 129195:
        assert a <= 1186
        assert 8 * a > hot + 1280 + 4 * 576
    assert a <= 1855 and entropy(2) + entropy(1) > 2 * K + 372
    assert 8 * a > hot + 1280 + 2048
    assert 8 * a > hot + 1280 + 2048 + 4 * 576 or a <= 1392


def few(a, K, m, k):
    if m == 1:
        return
    s = min(44, 2 + 4 * (m - 1))
    g = 256 * a - loss(m) - 2 * 18432
    assert max(4 * 5888, g) > s * k + 171
    if g > (s - 1) * k + 129195:
        return
    hot = (2 * 18432 + 125611 + 2 * k) // 32
    if m == 2:
        return two(a, K, k)
    if m == 3:
        return three(a, K, k, hot)
    longest = 256 * a - 2 * 18432 - loss(m - 1) > (1 + 4 * (m - 2)) * k + 129195
    assert longest
    x = next(
        t for t in range(1, 12) if entropy(m - 1) + min(entropy(t), 32768) > 3 * K + 397
    )
    y = next(
        t for t in range(1, 12) if entropy(m - 1) + min(entropy(t), 32768) > 2 * K + 372
    )
    assert y <= x <= m - 1 and m <= 8
    if m >= 6:
        y = x
    assert 8 * a > hot + 1280 + 2048 + 4 * sum(
        words(l + 1) + 64 for l in range(1, x)
    ) + 4 * sum(words(l) + 64 for l in range(1, y))


def support():
    assert bound(4352 + 1024, 3) + 170 < 5887
    assert bound(2 * 4352 + 1024, 3) + 170 < 32767
    assert 4 * 511 < 2048
    c = cost((4 * 320 + 6 * 832) // 8)
    assert 4 * 5888 > 6 * (cost(320) + 163) + 171
    assert 5 * 5888 > 6 * (c + 163) + 171
    assert 3 * 5888 > 4 * c + 422
    c = cost((4 * (320 + 576 + 832) + 2 * 832) // 8)
    assert entropy(2) > 2 * c + 450
    assert Fraction(7, 8) * (1 - Fraction(44, 512)) - Fraction(3, 4) > Fraction(1, 32)
    assert 149 + 9 + 5 == 163
    assert (
        6 * 9 * Fraction(7, 8) + 6 + 8 * 2 * Fraction(1, 8) + 6 * 2 * Fraction(1, 8) + 1
        < 59
    )


if __name__ == "__main__":
    support()
    for a in range(1, 1 + (34700 + 4608) // 8):
        for K in [cost(a)] + ([5317] if 1046 <= a <= 1101 else []):
            k = K + 163
            m = next(t for t in range(1, 12) if entropy(t) >= 2 * K + 450)
            assert m <= 8
            many(a, K, m, k)
            few(a, K, m, k)
    print("three bands on rows 1,2,4,5,10,11")
