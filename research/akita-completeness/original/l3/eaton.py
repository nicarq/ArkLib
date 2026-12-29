from math import ceil, isqrt

from rows import MASS, F, M, cache, cases, comb, hyper

N = 372
S = 1 << 100


def coeff(m, x, t):
    d = 10**17
    z = isqrt((m * 256 * d * d) // N)
    if z * z * N < m * 256 * d * d:
        z += 1
    return F(
        sum(
            comb(N, i) * max((2 * i - N) * z - t * d, 0) ** 3
            for i in range(N // 2 + 1, N + 1)
        ),
        2**N * (d * (x - t)) ** 3,
    )


def table(h=430, j=466):
    return [ceil((coeff(m, 496, h) + coeff(m, 529, j)) * S) for m in range(N + 1)]


def verify():
    for low, mid, high, m, c in cases():
        t = 39 * mid + 118 * high
        diff = [
            1000 * M * a - MASS * ((1000 - t) * b + t * d)
            for a, b, d in zip(c, hyper(m), hyper(m - 1))
        ]
        acc = s = 0
        for z in reversed(diff):
            acc += z
            s += acc
            assert s <= 0
        assert acc == 0
    for a in range(127):
        for b in range(a + 2, 127):
            u = product(hyper(a), hyper(b))
            v = product(hyper(a + 1), hyper(b - 1))
            acc = s = 0
            for x, y in zip(reversed(u), reversed(v)):
                acc += x - y
                s += acc
                assert s <= 0
            assert s == acc == 0


def product(x, y):
    out = [0] * (len(x) + len(y) - 1)
    for i, a in enumerate(x):
        if a:
            for j, b in enumerate(y):
                if b:
                    out[i + j] += a * b
    return out


@cache
def balanced(m):
    w = [1]
    for j in range(12):
        w = product(w, hyper((m + j) // 12))
    assert len(w) == 373 and sum(w) == M**12
    return w


def costs(h, j, end=215):
    H = table(h, j)
    for i in range(2, len(H)):
        H[i] = max(H[i], 2 * H[i - 1] - H[i - 2])
    assert all(0 <= b - a <= c - b for a, b, c in zip(H, H[1:], H[2:]))
    C = [
        F(sum(w * t for w, t in zip(balanced(m), H)) * 65536, S * M**12)
        for m in range(end + 1)
    ]
    assert all(0 <= b - a <= c - b for a, b, c in zip(C, C[1:], C[2:]))
    return [F(0)] + [
        v - F(1235 * m, 128000 * min(m, 24)) * (v - C[max(m - 24, 0)])
        for m, v in enumerate(C)
        if m
    ]


def value(E, C):
    m, k = divmod(E, 256)
    return ceil(((256 - k) * C[m] + k * C[m + 1]) * 10**9 / 256)


if __name__ == "__main__":
    verify()
    assert F(915200696, 10**9) ** 4096 < F(1, 2**523)
    for h, j in [(430, 466), (425, 462), (418, 457)]:
        C = costs(h, j)
        if (h, j) == (425, 462):
            assert value(46000, C) == 915200696
        print(
            h,
            j,
            [
                (e, value(e, C))
                for e in (43008, 45000, 46000, 47000, 48000, 50000, 51500)
            ],
        )
