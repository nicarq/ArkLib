from functools import cache
from itertools import combinations

domain = range(1024)


def pos(i):
    return divmod(16768 + 11 * i, 256)


def complete(r, s):
    return {i for i in domain if r <= pos(i)[0] < s and pos(i)[1] <= 245}


C = [complete(r, r + 1) for r in range(65, 110)]


@cache
def cols(c):
    return {
        r: divmod(x, 11)
        for r in range(65, 110)
        if 0 <= (x := 256 * r + c - 16768) < 11264
    }


no_top = [
    {
        i
        for c in range(256)
        if b * 1024 <= 48 * c and 48 * c + 15 < (b + 1) * 1024
        for i, u in cols(c).values()
        if 8 * u % 11 <= 2
    }
    for b in range(12)
]


def match(p):
    q = (p - 171) % 512 + 512 * (p // 512)
    return [
        (z // 48, (q + 1024 * b) // 48)
        for b in range(12)
        if (z := p + 1024 * b) // 16 % 3 == 0
    ]


PAIRS = {tuple(match(p)) for p in range(1024)}


def terms(c, t):
    return {
        (i, cols(t)[r][0])
        for r, (i, u) in cols(c).items()
        if r in cols(t) and i != cols(t)[r][0]
    }


ISOL = [tuple(terms(c, t) for c, t in row) for row in PAIRS]
NEAR = [
    {
        i
        for i in complete(65, 109)
        if 64 * b <= 3 * pos(i)[1] and 3 * (pos(i)[1] + 10) + 1 < 64 * (b + 1)
    }
    for b in [0, 1, 2, 3, 4, 5, 10, 11]
]
LATE = [complete(max(66, 8 * b - 123), 8 * b - 116) for b in range(23, 29)]
ALIGNED = [
    {i for i in complete(r, s) if pos(i)[1] % 8 == 0} for r, s in [(78, 96), (96, 109)]
]
EXCLUDE = set(range(32)) | {64 * a + t for a in range(4) for t in range(12, 22)}
LAST = [
    {i for i in a if EXCLUDE.isdisjoint(range(pos(i)[1], pos(i)[1] + 11))}
    for a in C[1:-1]
]


def windows(b, l):
    return [
        {
            x // 11
            for r in range(65, 109)
            if (x := 256 * r + j - 16768) // 11 == (x + l - 1) // 11
        }
        for j in range(257 - l)
        if 3 * j >= 64 * b and 3 * (j + l - 1) < 64 * (b + 1)
    ]


def modular(m, S):
    return {i for i in domain if i % m in S}


def profile(keep, L):
    h = min(sum(i in keep for i, u in cols(c).values()) for c in range(256))
    dense = min(len(x & keep) for x in C + no_top)
    iso = min(
        sorted(sum(i in keep and j not in keep for i, j in a) for a in z)[-2]
        for z in ISOL
    )
    eight = [
        {i for i in complete(r, s) if (-pos(i)[1]) % 8 <= 3}
        for r, s in [(78, 96), (96, 109)]
    ]
    simple = min(len(x & keep) for x in NEAR + LATE + eight)
    last = sum(bool(x & keep) for x in LAST)
    hits = tuple(
        max(len(keep & x) for x in windows(b, l))
        for b in range(6, 10)
        for l in (L, 10 if b == 6 else 9)
    )
    assert h >= 8 and min(dense, iso, simple) >= 1 and last >= 42
    assert all(g >= r for g, r in zip(hits, (9, 4) * 4))
    print(len(keep), L, h, dense, iso, simple, last, hits)


if __name__ == "__main__":
    for i in (0, 1):
        profile(modular(2, (i,)), 7)
    for i in (0, 1, 2):
        profile(modular(3, (i,)), 6)
    for i, j in combinations(range(3), 2):
        profile(modular(3, (i, j)), 7)
