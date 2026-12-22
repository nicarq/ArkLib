from fractions import Fraction as F
from functools import lru_cache
from math import ceil, comb

import counts as C
from counts import B
from extreme import nonbinary, parity
from peak import factor


@lru_cache(None)
def deck(n, m, r):
    return min(F(comb(n, k) * r**k, comb(n - m, k - m)) for k in range(m, n + 1))


@lru_cache(None)
def signed(delta):
    m = delta // 15
    return sum(
        deck(32, min(32, m - 2 * j), 3) * deck(96, j, 3)
        for j in range(min(m // 2, 96) + 1)
    ) / (B * 2**31)


@lru_cache(None)
def four(delta):
    maxp = F(0)
    for s in range(min(delta // 15, 32) + 1):
        for t in range(min((delta // 15 - s) // 2, 96) + 1):
            m = (delta - 15 * (s + 2 * t)) // 48
            p = sum(
                deck(32 - s, min(32 - s, m - 2 * j), 2) * deck(96 - t, j, 2)
                for j in range(min(m // 2, 96 - t) + 1)
            )
            maxp = max(maxp, p * 2 ** (s + t))
    return maxp / B


def defect(delta):
    return min(nonbinary(delta), max(signed(delta), four(delta)))


def binaryball(r, delta):
    m = delta // (64 * (64 // r))
    return sum(
        comb(r // 2, i) * comb(3 * r // 2, j)
        for j in range(m // 2 + 1)
        for i in range(m - 2 * j + 1)
    )


def classes():
    import extreme

    forced = set()
    hist = [0] * 32
    for n, k in C.layers():
        fields = []
        for i in range(8):
            a = sum(j < n for j in range(i, 128, 8))
            b = sum(j in forced for j in range(i, 128, 8))
            fields.append(
                [
                    [comb(a, l) if (l + b) % 2 == s else 0 for l in range(a + 1)]
                    for s in [0, 1]
                ]
            )
        for v in range(256):
            p = [1]
            for i in range(8):
                p = extreme.poly(p, fields[i][(v >> i) & 1], k)
            label = (v & 15) ^ (v >> 4) ^ (((v >> 4).bit_count() % 2) << 4)
            hist[label] += p[k]
        forced.add(n)
    assert sum(hist) == B
    return F(max(hist), B), F(max(hist[i] + hist[16 + i] for i in range(16)), B)


def local(delta, p5, p4):
    assert delta < 1024
    large = max(parity(r) * binaryball(r, delta) for r in [16, 32, 64])
    b8 = parity(8) * binaryball(8, delta)
    assert p5 < F(63, 1000) and p4 <= F(1, 4) and b8 <= F(1, 16)
    low = F(235, 1000)
    assert F(comb(121, 31), B) < low
    assert (F(314, 1000) + F(comb(120, 31), B)) / 2 <= low
    free = max(p5, large, b8, defect(delta))
    active = low + (1 - low) * free
    other = F(296001, 10**6) + max(defect(delta), large)
    y = max(active, F(126, 1000) + defect(delta) + F(61, 10**6), other)
    print(
        "local",
        14336 - delta,
        "active",
        float(active),
        "inactive",
        float(other),
        "selected ppb",
        ceil(10**9 * factor * y),
    )
    return y


if __name__ == "__main__":
    p = classes()
    print("five four", tuple(float(z) for z in p))
    for d in [
        0,
        127,
        255,
        319,
        383,
        431,
        479,
        511,
        543,
        575,
        599,
        639,
        659,
        679,
        703,
        719,
    ]:
        print(
            "defect",
            d,
            float(nonbinary(d)),
            float(signed(d)),
            float(four(d)),
            float(defect(d)),
        )
        y = local(d, *p)
        if d <= 659:
            assert factor * y < F(299, 1000)
