from collections import Counter
from fractions import Fraction as Q
from math import comb, factorial

assert __debug__
q = 2**32 - 99
n = 2048


def digits(x, b, h):
    hi = min(q // 2, (b // 2 - 1) * sum(b**i for i in range(h)))
    x %= q
    if x > hi:
        x -= q
    out = []
    for _ in range(h):
        x, v = divmod(x + b // 2, b)
        out.append(v - b // 2)
    assert not x
    return out


def example():
    seen = set()
    classes = Counter()
    for b in range(1024):
        a = b % 30 if b < 256 else 0
        pos = [(640 + b, a + 1)]
        if b < 256:
            pos.append((b, a))
            classes[a] += 1
        for c, s in pos:
            j, i = divmod(c, 5)
            h = 2048 * (512 * b + j) + s
            assert 0 <= h < 2**30 and h not in seen
            seen.add(h)
            assert digits(128**i, 128, 5) == [int(z == i) for z in range(5)]
            assert 0 <= s < 31 and 32 * 63 + s < n
    assert sum(classes.values()) == 256 and max(classes.values()) == 9
    assert 63 * 32 + max(classes) <= n - 2
    assert (256 * 256 - 2558 + 255) // 256 == 247
    cap = sum((2**m - 1) for m in classes.values()) * Q(1, 2**41)
    assert cap < Q(1, 10**8)
    return cap


def prefix(n, k, r):
    if r == 0:
        return 0
    if k == 1:
        return 1
    assert 1 < k <= n and r <= comb(n, k)
    j = max(i for i in range(k, n + 1) if comb(i, k) <= r)
    return comb(j - 1, k - 1) + prefix(j, k - 1, r - comb(j, k))


def failure(t):
    x = Q(t * t, 2 * 110 * 31 * 16)
    return 1 / sum(x**j / factorial(j) for j in range(100))


def check():
    cap = example()
    assert comb(64, 31) * comb(33, 10) >= 2**87
    hit = Q(prefix(128, 31, 2**98), 2**98)
    assert hit >= Q(31, 128)
    loss = 256 * 2048 * (failure(1912) + failure(2185))
    assert loss < Q(2, 10**9)
    assert q <= 16**8 and 2 * 7 * (16**8 - 1) // 15 < q
    assert digits(0, 16, 8) == [0] * 8
    assert sum(v * 16**i for i, v in enumerate(digits(q - 1, 16, 8))) == -1
    assert 29920 == 58 * 512 + 224
    total = sum(16**i for i in range(8))
    assert 7 * total + 1 - q >= -8 * total
    assert divmod(q, 16) == (268435449, 13)
    mass = 1 - cap - loss - (1 - hit) ** 45
    assert mass - Q(1, q) > Q(99999, 100000)
    assert mass - Q((q + 15) // 16, q) > Q(93749, 100000)
    print(
        "root rank failure",
        float(cap),
        "L1 tap",
        float(hit),
        "mass lower bound",
        float(mass),
    )


if __name__ == "__main__":
    check()
