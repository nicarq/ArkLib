from functools import cache
from math import comb

from parity import case, layout, newcuts

from middle import entropy, words


@cache
def cost(a):
    return (
        4 * (a + 64 - 1)
        + comb(a + 64 - 2, 64 - 1).bit_length()
        + comb(127, 64 - 1).bit_length()
        + 1
    )


def loss(m, k=0):
    return sum(
        4
        * sum(
            32 * (words(t)) - max(0, entropy(l) + 256 * (t == l) - k)
            for t in (l, l + 1)
            if t
        )
        for l in range(m)
    )


def many(a, K, m, k):
    assert 3 * min(entropy(m), 32768) > 4 * k + 171
    for q in range(2, 5):
        v = 4 * k + 171 - q // 2 * entropy(m) - q % 2 * min(32768, entropy(m))
        if v < 0 or 2 * v < (6 - q) * max(0, 5888 - k):
            continue
        if (
            m >= 2
            and 32 * (7 * a - 1024 * q) - loss(m)
            > (4 * (m - 1) - 1) * k + 12288 * (m - 1) + 171
        ):
            continue
        if 224 * a > q * 32768 + loss(m, k) + v:
            continue
        assert q == 2 or (q == 3 and m == 8)
        if m == 2:
            assert a > 512 and 4 * (5888 - k) > v
            continue
        assert m in [3, 8]
        x = 2 if m == 3 else 5
        e = min(entropy(x), 32768) - k
        assert e > 0
        w = 2 * (v // e)
        assert 7 * a > 1024 * q + 1024 * w + 1024 + 4 * sum(
            words(l) + words(l + 1) for l in range(1, x)
        )


def two(a, K, k):
    assert 2 * 5888 > 2 * K + 376
    assert K + 170 < 5887
    if 224 * a > 2 * 14336 + 1024 * 32 + 4 * (512 * 32 - 5888) + 5 * k + 125611:
        return
    if 224 * a <= 2 * 14336 + 1024 * 32 + 4 * (256 * 32 - 5888) + 5 * k + 125611:
        assert a <= 1100
    assert a <= 1144
    assert cost(512) * 2 + 450 < 5888
    assert 2 * 5888 > 3 * cost(768) + 403


def three(a, K, k, hot):
    if 224 * a <= 2 * 14336 + loss(2) + 5 * k + 129195:
        assert a <= 1186
        assert 7 * a > hot + 1024 + 4 * 512
    assert a <= 1855 and entropy(2) + entropy(1) > 2 * K + 376
    assert 7 * a > hot + 1024 + 2048
    assert 7 * a > hot + 1024 + 2048 + 4 * 512 or a <= 1481


def few(a, K, m, k):
    if m == 1:
        return
    s = min(44, 2 + 4 * (m - 1))
    g = 224 * a - loss(m) - 2 * 14336
    assert max(5 * 5888, g) > s * k + 171
    if g > (s - 1) * k + 129195:
        return
    hot = (2 * 14336 + 125611 + 2 * k) // 32
    if m == 2:
        return two(a, K, k)
    if m == 3:
        return three(a, K, k, hot)
    longest = 224 * a - 2 * 14336 - loss(m - 1) > (1 + 4 * (m - 2)) * k + 129195
    assert longest
    x = next(
        t for t in range(1, 12) if entropy(m - 1) + min(entropy(t), 32768) > 3 * K + 403
    )
    y = next(
        t for t in range(1, 12) if entropy(m - 1) + min(entropy(t), 32768) > 2 * K + 376
    )
    assert y <= x <= m - 1 and m <= 8
    if m >= 6:
        y = x
    assert 7 * a > hot + 1024 + 2048 + 4 * sum(
        words(l + 1) for l in range(1, x)
    ) + 4 * sum(words(l) for l in range(1, y))


def shared(n, d, h, common=False):
    k = cost(d)
    p = d + ((h - 323 - 522 * common) // (n + 1) - 32 - k) // 4
    assert p >= 0 and h > 322 + 522 * common + (n + 1) * (4 * (p - d) + k + 32)
    if p < d:
        assert h > 322 + 10 * common + (n + 1) * (k + 32) - n * (p + 1 + 256 * common)


def weighted():
    assert 7 * 1144 + 6 - 6 * 1100 <= 1420
    shared(3, 1100, 17664, True)
    g = cost(1420) - 4 * 1420
    p = (17664 - 323 - 4 * 1420 - 4 * (g + 32)) // 12
    assert 17664 > 322 + 4 * 1420 + 4 * (g + 32) + 12 * p
    assert (
        17664 * 7
        > 7 * (332 + 4 * (g + 32) - 3 * (p + 1)) + 16 * (7 * 1144 + 6) - 12 * 7 * 256
    )


def run():
    for rev in (False, True):
        rows = {
            tuple((l, t, int(0 < l < 11 and ((l == t) ^ rev))) for l, t, s in p): n
            for p, n in layout().items()
        }
        assert (
            max(
                sum(32 * words(t) - entropy(l) - 256 * s for l, t, s in p) for p in rows
            )
            <= 14336
        )
        d = 190464
        while d > 34400:
            a = d // 7
            b = 4 * a // 5
            z = min(case(rows, cost(a) + 163 - b, 125611 + 5 * b, c) for c in newcuts)
            assert z < d
            d = z
    for a in range(1, 34400 // 7 + 1):
        K = cost(a)
        k = K + 163
        m = next(t for t in range(1, 12) if entropy(t) >= 2 * K + 450)
        assert m <= 8
        many(a, K, m, k)
        few(a, K, m, k)
    shared(4, 1144, 23552)
    shared(1, 1186, 11776)
    shared(2, 1855, 23552)
    shared(2, 1481, 17664, True)
    weighted()


def prices():
    assert 2**98 < comb(127, 31)
    masks = 2**129
    for field in (0, 1):
        total = 0
        for d in range(32):
            for s in range(32 - d):
                b = 2 * (31 - d - s)
                total += (
                    comb(127, d)
                    * comb(127 - d, b)
                    * 2 ** (b + field * d)
                    * (
                        comb(b, b // 2)
                        * comb(127 - d - b, s)
                        * 2 ** (s + d * (1 - field))
                    )
                    ** 2
                )
        assert total * 2 ** (304 + field) < masks**5
    assert 512 - 44 - 3 * 128 > 64 and 150 + 9 + 3 <= 163
    assert 153 + 1 + 168 == 322 and 26 + 129 > 154
    assert (2**18 + 4096 + 8) * 8 * 3 * 3 * 1001 < 2**18 * 76 * 1000
    assert (2**18 + 4096 + 8) * 5 * 3 * 3 * 1001 < 2**18 * 48 * 1000
    assert 4 * 255 < 1024
    assert 8 * (256 + 63) + cost(256) - 4 * (256 + 63) <= cost(768)
    assert cost((2 * 4352 + 1024) // 7) + 170 < 32767
    assert (4 * 256 + 6 * 768) // 7 == 804
    for r in range(3, 7):
        k = cost(min(804, 256 * (r - 2)))
        assert r * 5888 > 6 * (k + 163) + 171
        assert (r - 2) * 5888 > (r - 1) * (k + 27) + 322
    assert 2 * cost((4 * (256 + 512 + 768) + 2 * 768) // 7) + 450 < 11776


def verify_layout():
    from collections import Counter

    for r in (0, 1, 2, 3, 4, 5, 10, 11):
        c = range(64 * r // 3, (64 * r + 63) // 3 + 1)
        rev = r in (0, 3)
        l = c[:-1] if rev else c[1:]
        actual = Counter()
        for i in range(66, 110) if c.start < 128 else range(65, 109):
            s = 256 * i - 16768
            row = []
            for g in {(s + j) // 11 for j in c}:
                width = sum((s + j) // 11 == g for j in c)
                visible = [(s + j) % 11 for j in l if (s + j) // 11 == g]
                n = len(visible)
                prefix = int(0 < n < 11 and visible[0] == 0)
                assert prefix == int(0 < n < 11 and ((n == width) ^ rev))
                row.append((n, width, prefix))
            actual[tuple(sorted(row))] += 1
        assert actual == {
            tuple(
                sorted((n, t, int(0 < n < 11 and ((n == t) ^ rev))) for n, t, s in p)
            ): v
            for p, v in layout().items()
        }
        if r in (1, 4, 10):
            assert (r + 1) * 64 // 3 == l[-1]


if __name__ == "__main__":
    assert __debug__
    verify_layout()
    prices()
    run()
    print("fourth half comparison on at least five rows")
