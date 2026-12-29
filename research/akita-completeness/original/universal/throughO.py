from fractions import Fraction
from functools import cache
from math import comb


@cache
def moment(v, k):
    if len(v) == 1:
        return v[0] * k
    l, r = v[: len(v) // 2], v[len(v) // 2 :]
    if not any(l):
        return moment(r, k)
    if not any(r):
        return moment(l, k)
    first = (moment(l, k * 2) + moment(r, k * 2)) // 2
    if k == 1:
        return first
    second = (
        8 * (127 - (comb(k, 2) - 1).bit_length())
        + (moment(l, k - 1) + moment(r, k - 1)) // 2
    )
    return min(first, second) - 8


def order(p):
    return [sum(((i >> k) & 1) << int(b) for k, b in enumerate(p)) for i in range(256)]


def score(U, p, rep, lost=-1):
    return (
        min(
            moment(
                tuple(
                    22 if c in U and (8 * c + k) % 11 < 8 else 0
                    for c in order(p)
                    if lost == -1 or ((c >> lost) & 1) == v
                    for _ in range(rep)
                ),
                1,
            )
            for k in range(11)
            for v in range(2 if lost != -1 else 1)
        )
        // 8
    )


def layout(j):
    J = range(j, j + 8)
    C = {(512 * r + k) // 3 for k in J for r in range(6)}
    terms = {
        (u, k): divmod(64 * u + k // 8 - 414, 10)
        for u in range(6, 12)
        for k in J
        if 3312 <= 512 * u + k < 5712
    }
    rows = {r for r, b in terms.values()} | {k // 8 for k in J if k < 240}
    V = {(1024 * v + c) // 48 for v in range(12) for c in C} | {
        (1024 * v + c) // 48 for v in rows & set(range(12)) for c in range(1024)
    }
    W = set(range(256)) - V
    return C, terms, rows, W


def check(j, p, s):
    C, terms, _rows, W = layout(j)
    assert {t for t in terms.values() if t[0] == 29} == {(29, j // 8)}
    assert 29 not in {k // 8 for k in range(j, j + 8)}
    assert len(C & set(range(224, 352))) <= 4
    assert all(512 * 11 + k < 5712 for k in range(j, j + 8))
    assert min((256 * a + c - 16768) // 11 for c in W for a in range(94, 109)) >= 640
    assert (
        max((8 * (256 * a + c - 16768) + 7) // 88 for c in W for a in range(94, 109))
        < 1024
    )
    certify(W, p, s)


def certify(W, p, s):
    U = set(sorted(W)[s::2])
    A = W - U
    assert len(A) >= 68 and len(W) >= 136
    assert sorted(p) == list("01234567")
    assert max(sum((8 * c + k) % 11 == 10 for c in W) for k in range(11)) <= 16
    assert score(U, p, 8) >= 301 and score(W, p, 4) >= 301
    assert score(U, p, 4) >= 190 and score(W, p, 2) >= 190
    assert min(score(U, p, 8, k) for k in range(8)) >= 190
    assert min(score(W, p, 4, k) for k in range(8)) >= 190
    print(len(W), len(A), p, s)


def collision(n):
    n -= n % 2
    t = 7 * n // 2
    return (
        Fraction(
            sum(
                (-1) ** j * comb(n, j) * comb(t - 8 * j + n - 1, n - 1)
                for j in range(t // 8 + 1)
            ),
            8**n,
        )
        if n
        else Fraction(1)
    )


def squared(n, r, w):
    p = Fraction(63, 64) ** (w * r)
    return sum(
        comb(n, k) * p**k * (1 - p) ** (n - k) * collision(k * w) ** (2 * r)
        for k in range(n + 1)
    )


def price():
    q = 2**32 - 99
    Q = q**4
    fail = Fraction(
        comb(8, 5) * sum(comb(75, k) * comb(53, 31 - k) for k in range(7)), 2**98
    )
    assert fail**12 * 2**170 < 1
    bad = Fraction(4 * 66, Q**2) + 512 * (Q - 1) * Fraction(Q - 1, Q - 2) ** 12 * (
        Fraction(1, 2**301) + Fraction(24, Q * 2**190)
    )
    assert 2 * bad * 2**161 < 1
    assert 8 * 68 - 2 * 16 >= 3 * (64 + 106)
    assert 8 * 136 - 2 * 16 >= 3 * 352
    high = Fraction(2, 2**318) * Fraction(2**106, 2**106 - 1)
    endpoints = Fraction(2 * q, 2**352) + Fraction(2 * q**4, 2**704)
    simple = 2 * q**2 * squared(16, 1, 4) ** 34
    mixed = 2 * q**4 * squared(14, 1, 4) ** 34 * Fraction(1, 2**136)
    doubles = 2 * q**4 * squared(8, 2, 1) ** 34
    assert 4 * (high + endpoints + simple + mixed + doubles) * 2**304 < 1
    assert Fraction(1, 2**153) + Fraction(1, 2**161) + Fraction(1, 2**170) + Fraction(
        1, 2**737
    ) + Fraction(1, 2**15000) < Fraction(1, 2**152)
    assert 2 ** (4 * 512 + 30000) < q ** (2047 - 128)


if __name__ == "__main__":
    assert __debug__
    for i, (p, s) in enumerate(
        zip(
            [
                "34507216",
                "50346712",
                "24075163",
                "24075163",
                "24075163",
                "67103452",
                "24075163",
                "24075163",
                "24075163",
                "07645132",
            ],
            [0, 0, 0, 0, 1, 0, 0, 1, 0, 0],
            strict=True,
        )
    ):
        check(8 * i, p, s)
    price()
