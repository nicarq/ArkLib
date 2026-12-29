from fractions import Fraction as F

assert __debug__


def letter(t, k):
    u = 1024 * t + k - 15808
    if not 0 <= u < 110 * 128:
        return None
    a, l = divmod(u, 128)
    return (a % 11 if 66 <= a <= 108 else 11 + a, l // 16)


def test(rr, r):
    J = [
        j
        for j in range(272, 416)
        if (512 * r + j) % 3 == 0 and 272 <= j - ((512 * r + j) % 48) < 416 - 45
    ]
    assert len(J) in (32, 48)
    J = J[:32]
    T = {letter(a, (512 * s + j) // 3) for j in J for s in rr for a in range(30)}
    cost = sum(
        128
        for j in J
        for s in rr + [r]
        if (
            (s == 2 and ((512 * s + j) // 3) % 8 < 4)
            or (s == 4 and 784 <= (512 * s + j) // 3 < 816)
        )
    )
    good = [
        a
        for a in range(24, 29)
        if all(letter(a, (512 * r + j) // 3) not in T for j in J)
    ]

    assert max(J) < 400 and all((j - 240) // 8 < 20 for j in J)
    assert all((512 * r + j) % 3 == 0 for j in J)
    for start in (0, 16):
        assert (512 * r + J[start]) % 48 == 0
        assert all(J[t] == J[start] + 3 * (t - start) for t in range(start, start + 16))
    assert len({letter(t, (512 * r + j) // 3) for t in good for j in J}) == 10
    assert all(
        sum(
            letter(a, (512 * r + j) // 3) == letter(t, (512 * r + j) // 3)
            for a in range(30)
        )
        == 1
        for t in good
        for j in J
    )

    return (
        32 * (464 - 74) - 512 - cost - 2048 - 512 * (len(rr) + 2) - 127 * 11,
        good,
        cost,
        min(J),
        max(J),
    )


seq = [0, 1, 4, 3, 5, 2]
for i, r in enumerate(seq):
    margin, good, cost, l, h = test(seq[:i], r)
    assert margin >= 203 and good == list(range(24, 29))
    print(r, l, h, cost, margin)
q = 2**32 - 99
assert F(2**32, q) ** 512 < F(1001, 1000)
assert 4096 * (
    F(2 ** (128 - 75), 2**98) ** 4 + 2 * 6 * F(1001, 1000) * F(1, 2**203)
) + F(1, 2**3066) < F(1, 2**167)
