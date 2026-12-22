from counts import Q, B, marks, F, comb, layers, floor, lru_cache
from math import ceil

N = 64
L = [(n, k) for n, k in layers() if n >= 117]
AUX = min(
    sum(2048 - a <= 16 * j <= 2048 - a + 64 for j in range(117))
    for a in range(256, 1792)
)
assert AUX == 4
SAME = sum(comb(n - 5, k) - comb(n - 5 - AUX, k) for n, k in L)
EMPTY = sum(comb(n - 5, k) for n, k in L)
OTHER = sum(comb(n, k) - comb(n - AUX, k) for n, k in L)
EXTRA = min(SAME, F(EMPTY * OTHER, B))


def bad(plane):
    D = 16**plane
    s = Q % (8 * D)
    return F(ceil(F(Q, 8 * D)) * (2 * D - 1 + min(2 * D - 1, s, 8 * D - s)), Q)


def weak_pair(p, t):
    return sum(
        comb(N, j) * p**j * (1 - p) ** (N - j) for j in range(N + 2 - 2 * t, N + 1)
    )


@lru_cache(None)
def weak(m, z):
    return min(
        F(1), min(F(i + 1, 2 * m) + (m - 1) * z / (2 * i) for i in range(1, m + 1))
    )


def strong(p, t):
    z = weak_pair(p, t)
    valid = sum(
        comb(5, j) * comb(n - 5, k - j) * (1 - weak(comb(5, j) * 2**j, z))
        for n, k in L
        for j in range(1, 6)
    )
    return (valid + EXTRA * (1 - z) / 2) / B


def benefits(out):
    for plane in (1, 4, 7):
        p = bad(plane)
        plate = [strong(p, t) for t in range(1, 33)]
        gain = sum((out[j + 1] - out[j]) * x for j, x in enumerate(plate))
        yield 14 + plane, p, gain


if __name__ == "__main__":
    out = marks()
    for i, p, g in benefits(out):
        print("group", i, "bad ppm", ceil(p * 10**6), "gain", floor(g))
