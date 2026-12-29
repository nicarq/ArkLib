from fractions import Fraction as Q

assert __debug__
q = 2**32 - 99
D = 2048
eta = Q(1 << 32, q)


def native(P):
    assert P in (1, 2, 4)
    density = eta ** (P * D)
    loss = Q(0)
    for r in range(1, 257):
        R = 80 * P * r if r < 128 else 88 * P * r - 2048 * P
        bits = (8 * R - 16 * P * r) // 3
        loss += 4 * Q(q ** (2 * r - 1), 2**bits)
    return density * loss


def response(P):
    assert P in (1, 2, 4)
    pairs = [
        (r, list(range((64 * r + 2) // 3, (64 * r + 2) // 3 + 10)), 0, 0)
        for r in range(3)
    ]
    pairs.extend(
        [
            (6, list(range(140, 149)), 2047, 2304),
            (7, list(range(153, 163)), 0, 0),
            (8, list(range(172, 182)), 255, 0),
        ]
    )
    pay = Q(40, 2**645)
    density = eta ** (P * D)
    assert all(pow(q, h, 11) != 1 for h in [1, 2, 3, 4]) and pow(q, 5, 11) == 1
    for r, C, e, u in pairs:
        assert all(len([c for c in C if c % P == j]) <= 10 for j in range(P))
        assert all(0 <= 3 * c - 64 * r <= 61 and c // 128 == (c + 64) // 128 for c in C)
        assert all(c + 64 < 128 if r < 3 else c + 64 >= 195 for c in C)
        if r == 6:
            assert min(3 * c - 64 * r for c in C) >= 32
        if r == 8:
            assert min(3 * c - 64 * r for c in C) >= 4
        for s in [1, 2]:
            k = 1024 * s * (len(C) - P) - e
            bits = max(2 * k, 3 * k - P * D - 1)
            n = bits - u - 4096 * s
            if r == 6 and P == 4:
                n += 2048 * s
                pay += density * 10 * (3 - s) * Q(1, 2**n)
            print("period", P, "r", r, "s", s, "bits", n)
            pay += density * 10 * (3 - s) * Q(1, 2**n)
    return pay * Q(1000000002, 10**9)


def opening(P):
    assert P in (2, 4)
    n = 5 if P == 2 else 6
    h = 12 if P == 2 else 16
    field = q**4
    point = (
        Q(2 * 15**4, field) ** 2
        + 2 * Q(15**8, field) ** 2
        + 4 * Q(15**h, field) ** (n - 3)
    )
    assert (field - 1) % 11
    for r in [66, 98]:
        assert len({(256 * b - 16768) % (11 * P) for b in range(r, r + 11)}) == 11
    costs = []
    for d in [0, *range(2048, 10241, 1024)]:
        for p in range(max(2048 * P, d), 2048 * P + d + 1, 1024):
            raw = 16 * d - 1
            digits = 11 * 128 * 3 * h - 2048 * P - 1
            both = digits + 16 * d - 32 * (d + 2048 * P - p) - 1 - 8192
            price = (
                max(raw - 8 * 2047, digits - 8 * 2302, both - 8 * 2302) - 4 * p - 2048
            )
            costs.append(price)
    assert min(costs) > 1000
    print("point", P, "surplus", min(costs))
    return point + 20 * 3 * Q(1, 2 ** min(costs))


def final(P):
    assert P in (2, 4)
    assert set(range(11 * P)) == {i % (11 * P) for i in range(32, 128)}
    assert all(
        0 <= 256 * b + i - 16768 < 11264 for b in (108, 109) for i in range(32, 128)
    )
    price = Q(0)
    for s in [1, 2]:
        k = 9 * P * 1024 * s - 2047
        m = 1024 if s == 1 else 3072
        x = 3 * k - 2048 * P - 1 - 32 * m
        n = 1024 * s * (12 - P) - 2047
        y = 4 * n - 2048 * s
        assert min(x, y) >= 2048
        price += (3 - s) * (Q(1, 2**x) + 4 * Q(1, 2**y))
    return price


if __name__ == "__main__":
    for P in [1, 2, 4]:
        assert native(P) < Q(1, 2**165)
        assert response(P) < Q(1, 2**630)
        if P > 1:
            assert final(P) < Q(1, 2**2045)
            assert opening(P) < Q(1, 2**159)
    print("periodic projections checked")
