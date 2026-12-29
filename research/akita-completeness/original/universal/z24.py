from fractions import Fraction as F

q = 2**32 - 99
assert __debug__


def letter(t, k):
    u = 1024 * t + k - 15808
    if not 0 <= u < 110 * 128:
        return None
    a, l = divmod(u, 128)
    return (a % 11 if 66 <= a <= 108 else 11 + a, l)


def half(x):
    i, l = x
    return i, 2 * (l // 16) + l % 2


def check(r):
    J = [j for j in range(272, 416) if (512 * r + j) % 6 == 0]
    assert len(J) == 24
    T = {}
    cost = 0
    for j in J:
        for s in range(r + 1):
            k = (512 * s + j) // 3
            for a in range(30):
                x = letter(a, k)
                if x is not None:
                    T[x] = T.get(x, 0) + 1
            if s == 2 and k % 8 < 4 or s == 4 and 784 <= k < 816:
                cost += 128
    P = {half(letter(24, (512 * r + j) // 3)) for j in J}
    assert len(P) in (3, 4) and all(i < 11 for i, h in P)
    assert all(T[letter(24, (512 * r + j) // 3)] == 1 for j in J)
    assert {
        k
        for s in range(r + 1)
        for j in J
        for k in [(512 * s + j) // 3]
        if 192 <= k < 840
    } <= set(range(224, 352)) | set(range(432, 688)) | set(range(768, 840))
    assert all((j - 240) // 8 < 22 for j in J)
    assert cost <= 3584
    assert 24 * (512 - 48) - cost - 2048 - 512 * (r + 2) - 11 * 127 - 32 * 10 >= 203
    print(r, len(P) * 128, cost)


for r in range(6):
    check(r)
assert F(2**32, q) ** 512 < F(1001, 1000)
assert 2 * 6 * 4096 * F(1001, 1000) * F(1, 2**203) + F(1, 2**3066) < F(1, 2**187)
