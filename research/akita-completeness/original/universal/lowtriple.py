from rich import bound, cost

from middle import entropy, words

assert __debug__


def loss(m, k=0):
    return sum(
        4 * sum(32 * (words(l) + 64) - max(0, entropy(l) + u - k) for u in (0, 256))
        for l in range(1, m)
    )


def test(a, step):
    K = cost(a)
    k = K + 163
    m = next(t for t in range(1, 12) if entropy(t) >= 2 * K + 450)
    assert m <= 7
    if m == 1:
        assert step * (5888 - k) > k + 6315
        return
    assert 3 * min(32768, entropy(m)) > 4 * k + 6315, ("ma", m)
    for q in range(2, 5):
        h = q // 2 * entropy(m) + q % 2 * min(32768, entropy(m))
        v = 4 * k + 6315 - h
        if v < 0 or 2 * v < (2 * step - q) * max(0, 5888 - k):
            continue
        if (
            32 * (step * a - 1024 * q) - loss(m)
            > (4 * (m - 1) - 1) * k + 12288 * (m - 1) + 171
        ):
            continue
        assert 32 * step * a > 32768 * q + loss(m, k) + v, ("mm", m)
    s = 2 + 4 * (m - 1)
    g = 32 * step * a - 2 * 12544 - loss(m)
    assert max(step * 5888, g) > s * k + 6315, ("fa", m)
    if g > (s - 1) * k + 135339:
        return
    hot = (131499 + 2 * k + 25088) // 32
    if m == 2:
        assert step - 3 > 4 and K + 170 < 5887
        assert 2 * 5888 > 2 * K + 372

    else:
        longest = (
            32 * step * a - 2 * 12544 - loss(m - 1) > (2 + 4 * (m - 2) - 1) * k + 135339
        )
        if longest:
            x = next(
                t
                for t in range(1, 12)
                if min(entropy(m - 1), 32768) + min(entropy(t), 32768) > 3 * K + 425
            )
        else:
            x = next(
                t for t in range(1, 12) if 2 * min(32768, entropy(t)) > 3 * K + 425
            )
        if longest and m == 3:
            assert entropy(2) + entropy(1) > 2 * K + 372
            assert x <= 2
            assert step * a > hot + 2048 + 4 * 320
            return
        assert step * a > hot + 2048 + 8 * sum(words(l) + 64 for l in range(1, x)), (
            "fc",
            m,
        )


if __name__ == "__main__":
    assert 8 - 2 > 4 and 4 * 255 < 1024
    assert bound(4352 + 1024, 3) + 170 < 5887
    for a in range(1, 1 + (28360 + 4608) // 8):
        test(a, 8)
    print("three joint bands on rows 0 and 3")
