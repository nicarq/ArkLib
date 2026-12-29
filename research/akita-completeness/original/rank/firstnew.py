from random import Random

assert __debug__


def choose(P):
    H = {j for j in P if j >= 130}
    L = {j for j in P if j < 126}
    assert (len(P), len(H), len(L)) == (100, 75, 24) and not P & {192, 193, 218, 219}
    assert min(sum(j % 6 == r for j in P) for r in [0, 2, 4]) >= 16
    assert max(sum(j % 11 == r for j in P) for r in range(11)) <= 13
    rng = Random(810)
    for _ in range(500):
        B = set()
        for b in [0, 2, 4]:
            X = sorted(j for j in H if j % 6 == b)
            B.update(rng.sample(X, 10))
        if not B & {92, 230, 236, 242, 248}:
            continue
        U = [
            j
            for j in sorted(H - B)
            if sum(k % 11 == j % 11 and k < j for k in H - B) < 3
        ]
        if len(U) >= 31:
            return B, U[:31]
    raise AssertionError


def first(P):
    B, U = choose(P)
    print(sorted(B), U)
    assert len(B) == 30 and len(U) == 31
    for r in range(1, 2049):
        if r >= 333:
            assert ((8 * 30 - 6) * r - 8 * 1663) // 3 - 32 * (2 * r - 1) >= 256
            continue
        n = (
            100
            if r == 1
            else 70
            if r < 64
            else 56
            if r < 145
            else 42
            if r < 188
            else 38
            if r < 260
            else 34
            if r < 299
            else 31
        )
        for g, cost in [
            (39, n * r + 1663),
            (24, (n if r == 1 else max(0, n - 45)) * r + 1663),
            (29, n * r + 1663),
        ]:
            assert (
                min(8 * (g * 1024 - cost) // 3 - 32768, 2 * (g * 2048 - cost) - 65536)
                - 32 * r
                >= 1024
            ), (r, n, g, cost)
        d = 15 if r == 1 else 13 * r if r < 64 else 1663
        top = 13 if n > 31 else 3
        price = ((8 * n - 2 * top) * r - 8 * d) // 3 - 32 * (2 * r - 1)
        assert price >= (186 if r == 1 else 190 if r == 2 else 256), (r, n, price)


if __name__ == "__main__":
    from latest import P

    first(P)
