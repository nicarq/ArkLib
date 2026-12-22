from math import isqrt

Q = 2**32 - 99
I = 983270775


def packed(x):
    y = [0] * 128
    for k in range(16):
        for u in range(4):
            i = 4 * k + u
            if u == 0:
                y[k] = x[i]
                y[64 + k] = x[i + 64]
            else:
                j = 64 + 4 * k + 4 - u
                y[16 * u + k] = x[i] + x[j]
                y[128 - 16 * u + k] = x[j] - x[i]
    return y


def block(y, i):
    z = y[-i:] + y[:-i]
    return [-v if j < i else v for j, v in enumerate(z)]


def column(i, taps):
    y = packed([int(i == t) for t in range(128)])
    r = i % 8
    z = block(y, r)
    if r < 4:
        z = [a + taps[r] * b for a, b in zip(z, block(y, 8 + r), strict=True)]
    return z


def project(y, s):
    return [(a + s * b) % Q for a, b in zip(y[:64], y[64:], strict=True)]


def determinant(columns):
    a = [c.copy() for c in columns]
    n = len(a)
    assert {len(c) for c in a} == {n}
    value = 1
    rank = 0
    for j in range(n):
        i = next((k for k in range(rank, n) if a[k][j] % Q), None)
        if i is None:
            continue
        if i != rank:
            a[rank], a[i] = a[i], a[rank]
            value = -value
        p = a[rank]
        value = value * p[j] % Q
        inv = pow(p[j], -1, Q)
        for r in range(rank + 1, n):
            if a[r][j] % Q:
                scale = a[r][j] * inv % Q
                a[r] = [(x - scale * y) % Q for x, y in zip(a[r], p, strict=True)]
        rank += 1
    return rank, value if rank == n else 0


def main():
    assert all(Q % k for k in range(2, isqrt(Q) + 1))
    assert I * I % Q == Q - 1
    for m in (128, 64):
        n = 2048 // m
        assert (
            next(k for k in range(1, 2 * n + 1) if pow(Q, k, 2 * n) == 1) == n // 2 > 4
        )
        print("width, chart count, minimum factor degree", m, n, n // 2)
    for taps in [(0, 0, 0, 0), (1, 1, 1, 1), (1, 2, 3, 4)]:
        b = [column(i, taps) for i in range(128)]
        full = determinant(b)
        halves = 1
        for s in (I, Q - I):
            p = [project(c, s) for c in b]
            for i in range(64):
                assert p[i + 64] == [s * u % Q for u in p[i]]
            single = determinant(p[:64])
            halves = halves * single[1] % Q
            assert (
                single[0]
                == {(0, 0, 0, 0): 54, (1, 1, 1, 1): 63, (1, 2, 3, 4): 64}[taps]
            )
            print("taps, sign, full, projected", taps, s, *full, *single)
        assert full[0] == 2 * single[0] and full[1] == halves


if __name__ == "__main__":
    main()
