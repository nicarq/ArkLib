from lowpair import sparse
from otherend import geometry_check
from rich import cost

from middle import entropy, words

assert __debug__


def loss(m, k=0):
    return sum(
        4 * sum(32 * (words(t) + 64) - max(0, entropy(l) - k) for t in (l, l + 1) if t)
        for l in range(m)
    )


def many(a, K, m, step, k):
    assert 3 * min(entropy(m), 32768) > 4 * k + 171
    for q in range(2, 5):
        v = 4 * k + 171 - q // 2 * entropy(m) - (q % 2) * min(entropy(m), 32768)
        if v >= 0 and 2 * v >= (2 * step - 8 - q) * max(0, 5888 - k):
            if (
                m >= 2
                and 32 * (step * a - 1024 * q) - loss(m)
                > (4 * (m - 1) - 1) * k + 12288 * (m - 1) + 171
            ):
                continue
            assert 32 * step * a > q * 32768 + loss(m, k) + v


def two(a, K, k, hot):
    assert 2 * 5888 > 2 * K + 372
    assert K + 170 < 5887
    for n in range(2, 5):
        for r in range(n, 5):
            if 9 * a > hot + 1280 + 576 * r:
                continue
            if (
                32 * 9 * a
                > 2 * 18432 + 1280 * 32 + r * (576 * 32 - 5888) + (1 + r) * k + 125611
            ):
                continue
            if n <= 3:
                if a > 320 * (n - 1):
                    continue
                assert n * 5888 > (n + 1) * (K + 25) + 322
            else:
                assert n * 5888 > (n + 1) * (K + 25) + 322 + 10 - n * 508


def three(a, K, k, hot):
    assert 32 * 9 * a > 2 * 18432 + loss(2) + 5 * k + 129195
    assert entropy(1) + entropy(2) > 2 * K + 372
    if 2 * entropy(2) > 3 * K + 397:
        if 9 * a <= hot + 1280 + 2048 + 4 * 576:
            assert entropy(2) + entropy(1) > 3 * K + 397 + 10 - 2 * 508
            assert 9 * a > hot + 1280 + 2048
    else:
        assert 9 * a > hot + 1280 + 2048 + 4 * (576 + 832)


def few(a, K, m, step, k):
    s = min(44, 2 + 4 * (m - 1))
    if s < 3:
        return
    g = 32 * step * a - loss(m) - 2 * 18432
    assert max((step - 4) * 5888, g) > s * k + 171
    if g > (s - 1) * k + 129195:
        return
    hot = (2 * 18432 + 125611 + 2 * k) // 32
    if m == 2:
        two(a, K, k, hot)
    elif m == 3:
        three(a, K, k, hot)
    else:
        if m == 4:
            assert 32 * 9 * a > 2 * 18432 + loss(3) + 9 * k + 129195
            assert entropy(3) + entropy(2) > 3 * K + 397
            assert 9 * a > hot + 1280 + 2048 + 4 * (576 + 320)
        else:
            x = next(
                t for t in range(1, 12) if 2 * min(32768, entropy(t)) > 3 * K + 397
            )
            assert step * a > hot + 1280 + 2048 + 4 * sum(
                words(l) + words(l + 1) + 128 for l in range(1, x)
            )


def support():
    c = cost((4 * 320 + 6 * 832) // 9)
    assert 5 * 5888 > 6 * (c + 163) + 171
    assert 3 * 5888 > 4 * c + 422
    c = cost((4 * (320 + 576 + 832) + 2 * 832) // 9)
    assert entropy(2) > 2 * c + 450
    assert 4 * 127 < 640
    assert 44 + 3 * 128 <= 512 - 64
    assert 149 + 9 + 3 <= 163
    assert 4 * 255 < 1024 and 9 - 2 * 2 > 4
    for r in [5, 6]:
        assert 9 - r >= 3
        assert 2 * (r + 4 - 9) < 3
        assert 3 * 319 < 1024
        assert 4 - (8 - r) == r - 4


if __name__ == "__main__":
    geometry_check()
    sparse(2)
    support()
    for a in range(1, 1 + (34400 + 4608) // 9):
        K = cost(a)
        k = K + 163
        m = next(t for t in range(1, 12) if entropy(t) >= 2 * K + 450)
        assert m <= 7
        many(a, K, m, 9, k)
        few(a, K, m, 9, k)
    print("two bands for rows 1, 2, 4, 5, 10, 11")
