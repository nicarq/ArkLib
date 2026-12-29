from fractions import Fraction as Q

assert __debug__
q = 2**32 - 99
eta = Q(2**32, q)
assert eta**2048 < 1 + Q(1, 16384) and Q(16385, 16384) ** 1024 < 2
assert eta ** (128 * 10) * Q(1000000002, 10**9) < Q("1.001")
assert eta ** (512 * 11) * Q("1.01") < 2


def low(r):
    J = [c for c in range(256) if 0 <= 3 * c - 64 * r < 64]
    if r == 7:
        J = [c for c in J if c >= 153]
    if r == 8:
        J = [c for c in J if 172 <= c < 184]
    if r == 9:
        J = [c for c in J if c >= 195]
    if r in (8, 9):
        assert min(3 * c - 64 * r for c in J) >= 4
    return J


def outer():
    assert all(
        2 * (8 * 353 * r - 2558) - 32 * 9 * r >= 244 + 2 * (r - 1)
        for r in range(1, 257)
    )


def trial(delta, d):
    assert delta in (0, 1, 2) and 4 * delta + d <= 8
    for r in range(12):
        J = low(r)
        e = 2558 if r == 6 else 511 if r == 7 else 766 if r in (8, 9) else 0
        for s in (1, 2):
            x = (
                7200 * len(J)
                - 32 * 1024 * delta
                - 65536 * (r == 6)
                - (8 // s) * (1024 * s * d + e)
                - 2048 * s
            )
            assert x > 4000, (delta, d, r, s, x)
    for r in (14, 15):
        n = 11 - 2 * delta
        e = 2813 if r == 15 else 0
        for s in (1, 2):
            k = 1024 * s * (2 * n - d - 5 * (r == 15)) - e
            assert 4 * k - 2048 * s >= 4000
    for s in (1, 2):
        k = 1024 * s * (96 - d) - 2558
        assert 2 * k - 32768 * delta - 98304 >= 4000
        y = 1024 * s * (12 - d) - 2558
        assert 4 * y - 2048 * s >= 4000
        assert 4 * 1024 * s * (20 - 9 - d) - 2048 * s >= 4000
    for r in range(23, 29):
        F = list(range(66, 69)) if r == 23 else [4 + 8 * (r - 16) + j for j in range(9)]
        assert 66 <= min(F) <= max(F) < 109 and len(F) <= 9
        assert 2 * 1024 * (256 - d) - 32768 * delta - 32768 * len(F) >= 4000
        if r == 23:
            assert 15808 + 128 * 66 - 1024 * r == 1024 - 20 * 16
            assert 15808 + 128 * 69 - 1024 * r == 1024 + 64
        else:
            assert 15808 + 128 * F[0] - 1024 * r == -64
            assert 15808 + 128 * F[-1] - 1024 * r == 960
    assert 15808 + 128 * 108 - 1024 * 29 == -64
    assert 15808 + 128 * 110 - 1024 * 29 == 192


def main():
    outer()
    for delta in range(3):
        trial(delta, 8 - 4 * delta)
        assert 768 - 11 * delta - (415 - 11 * delta) == 353
    assert Q(1, 2**219) + Q(2**30, 2**4000) + Q(2, 2**178) + Q(1, 2**18000) < Q(
        1, 2**176
    )
    print("296 products checked in 28 groups")


if __name__ == "__main__":
    main()
