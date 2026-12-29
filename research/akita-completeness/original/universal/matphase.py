from cohort import Q, value, verify

assert __debug__
q = 2**32 - 99
H = q**1024
assert Q(H**3 - 1, H - 1) / H**4 < 1
assert 2 * 2 * 8 * 3 * Q(5 * 8**9, q) ** 256 < Q(1, 2**677)
assert Q(101, 100) * Q(2**32, q) ** (8 * 2048) < Q(1011, 1000)
assert max(sum(i % 8 == j for i in [*range(6), *range(60, 65)]) for j in range(8)) == 2


def combo(s, m):
    assert m % 2 == 0
    R = Q(17, 20)
    p = Q(3, 32)
    d = 2 + m // 2
    return (
        value(8 * s * R, d, 128, p),
        value(8 * s / R, d + 1, 128, p),
        value(8 * s, d + 1, 128, p),
        value(16 * s, d + 1, 64, p),
    )


if __name__ == "__main__":
    verify()
    for m in [2, 4, 6, 8]:
        for s in range(6000, 10001, 500):
            x, y, z, w = combo(Q(s, 10**9), m)
            print(
                "W",
                m,
                s,
                x,
                y,
                z,
                w,
                float(Q(5 * (x + y) + 4 * z + 2 * w, 16000) + Q(11, 1000)),
                flush=True,
            )
