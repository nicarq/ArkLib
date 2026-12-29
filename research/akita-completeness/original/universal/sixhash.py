from collections import Counter
from fractions import Fraction as F
from math import factorial, prod

from bridge import choices
from hashlaw import comparison, tau
from outerbands import fresh

assert __debug__
q = 2**32 - 99
eta = F(2**32, q)
s = F(90, 10**6)
a = 224 * 8 * 1540
w = 224 * 8 * (16204 + 513)
b = 8 * 115248
n = 176


def upper(x):
    assert 0 <= x < 256

    def up(u):
        return F(-((-u * 10**22) // 1), 10**22)

    t = up(1 / (1 - x / 2**18))
    for _ in range(18):
        t = up(t * t)
    return t


def truncation():
    val = sum((s * w) ** i / factorial(i) for i in range(n))
    assert val + upper(s * a) * F(w, a) ** n < 2**966

    def grid(x):
        return (
            (sum(upper(x * j * j) for j in range(-16, 16)) / 32) ** 6
            * (1 + 2 * upper(x) + upper(4 * x))
            / 4
        )

    y = F(n, b)
    err = upper(s * (a - b)) * F(b, a) ** n * grid(y) ** 256 * grid(2 * y) ** 768
    assert err * 2**30 < (1 + F(n, 2**14)) ** (2**14)
    assert (1 + F(1, 2**30)) * (1 + F(1, 2**128)) < eta


def layout(r):
    j0 = 1 + 5 * (r - 16)
    rows = {
        j: (9 if j // 16 == j0 else 11 if 32 <= j < 80 else choices[4][j // 16])
        for j in range(512)
        if j // 16 != 13
    }
    assert len(rows) == 496
    for j, p in rows.items():
        i = p * 512 + j - 3312
        assert i % 512 == (j - 240) % 512 and i % 8 == j % 8
        assert (
            (i // 80 == r and i % 80 in range(32, 48))
            if p == 9
            else (i // 80 in fresh and i % 80 >= 32)
        )
    cnt = Counter(rows.values())
    assert tuple(cnt[j] for j in range(6, 12)) in [
        (64, 112, 96, 16, 160, 48),
        (64, 128, 96, 16, 144, 48),
    ]
    one = max(2**11 * tau**64, 2**21 * tau**62)
    assert one < F(1, 2**92)
    costs = {i: (966 if i == 9 else 3780) + 129 for i in cnt}
    err = 2 ** (4096 + sum(costs.values())) * one**496
    err += prod(1 + 2 ** costs[i] * one ** cnt[i] for i in cnt) - 1
    assert 7 * 2 * 256 * err < F(1, 2**350)
    print(r, j0, tuple(cnt[j] for j in range(6, 12)))


if __name__ == "__main__":
    comparison()
    truncation()
    for r in range(16, 23):
        layout(r)
    assert 2 * 32**2 < q
    assert 4 * q**64 * (33**2) ** (511 + 8 * 64) * 2**20000 < q**1024
    print("escape test 2^-20000; hash 2^-222; relative factor < eta")
