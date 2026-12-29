from math import comb

from rich import cost

from middle import entropy, geometry, words

assert __debug__


def geometry_check():
    for r in [2, 5, 11]:
        assert all(
            sum(1 for p, n in geometry(r).items() for _ in range(n) if (l, t) in p) == 4
            for l in range(11)
            for t in (l, l + 1)
            if t
        )
        for p in geometry(r):
            assert (
                sum(32 * (words(t) + 64 * (t < 11)) - entropy(l) for l, t in p) <= 18688
            )
            assert (
                sum(32 * (words(t) + 64 * (t < 11)) - entropy(l) for l, t in p)
                - 256 * (any(0 < l < 11 and l == t for l, t in p))
                <= 18432
            )
    assert 3 * 767 + 2 * 255 < 3 * 1024
    assert 6 * 511 < 4 * 1024
    assert cost((4 * 320 + 6 * 832) // 10) + 170 < 5887
    assert sum(comb(44, i) for i in (1, 2)) < 1024


def many(a, K, m, charge=151):
    k = K + charge
    x = sum(
        4 * sum(32 * (words(t) + 64) - max(0, entropy(l) - k) for t in (l, l + 1) if t)
        for l in range(m)
    )
    assert 3 * min(entropy(m), 32768) > 4 * k + 171
    for q in range(2, 5):
        v = 4 * k + 171 - q // 2 * entropy(m) - (q % 2) * min(entropy(m), 32768)
        if v >= 0 and 2 * v >= (12 - q) * max(0, 5888 - k):
            assert 320 * a > q * 32768 + x + v, (a, K, m, q)


def few(a, K, m, charge=151, cap=44):
    k = K + charge
    s = min(cap, 2 + 8 * (m - 1))
    if s < 4:
        return
    loss = (
        sum(
            4 * sum(32 * (words(t) + 64) - entropy(l) for t in (l, l + 1) if t)
            for l in range(m)
        )
        + 2 * 18432
    )
    assert max(6 * 5888, 320 * a - loss) > s * k + 171
    hot = (2 * 18432 + 129195 + 2 * k) // 32
    if m == 2:
        assert 2 * 5888 > 2 * K + 372
        if 10 * a <= hot + 1280 + 4 * 576:
            assert 3 * 5888 > 4 * K + 422 + 10 - 3 * 508, (a, K, m)
    elif m == 3:
        assert entropy(1) + entropy(2) > 2 * K + 372
        assert 10 * a > hot + 1280 + 4 * (576 + 320)
        if 2 * entropy(2) > 3 * K + 397:
            assert 10 * a > hot + 1280 + 2048 + 4 * 576
        else:
            assert 10 * a > hot + 1280 + 2048 + 4 * (576 + 832)
    else:
        x = next(t for t in range(1, 12) if 2 * min(32768, entropy(t)) > 3 * K + 397)
        assert 10 * a > hot + 1280 + 2048 + 4 * sum(
            words(l) + words(l + 1) + 128 for l in range(1, x)
        ), (a, K, m, x)


if __name__ == "__main__":
    geometry_check()
    for a in range(1, 1 + (35235 + 4608) // 10):
        K = cost(a)
        m = next(t for t in range(1, 12) if entropy(t) >= 2 * K + 450)
        assert m <= 6
        many(a, K, m)
        few(a, K, m)
    print("one band through the high-only edge")
