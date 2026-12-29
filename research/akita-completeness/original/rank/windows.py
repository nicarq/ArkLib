assert __debug__


def cells(a, b):
    return set(range(a, b))


def G(g):
    return [i for i in range(300) if ((414 + i) % 64) // 4 == g]


def allowed(g):
    blocks = {i // 10 for i in G(g) if i % 10 < 4}
    K = []
    for j in range(33, 215, 2):
        if j in (153,):
            continue
        if all(
            (u := 110 * s // 4 + j // 8) not in set(range(4)) | cells(60, 65)
            and (15808 + 128 * u + 16 * (j % 8)) // 1024 not in blocks
            for s in range(4)
        ):
            K.append(j)
    return K


def raw(b, s):
    t = (64 * b + s - 988) // 8
    return 4 <= t < 110 and not 60 <= t < 65


def plans(g):
    A = {
        b: sorted(i % 10 for i in G(g) if i // 10 == b and i % 10 < 4)
        for b in {i // 10 for i in G(g)}
    }
    J = set(sorted(j for j in allowed(g) if g or j > 53)[:10])
    assert len(J) == 10
    M = sum(len(A[b]) for b in A if b < 15)
    cases = []
    for b in sorted(A):
        if b >= 12:
            continue
        for n, a in enumerate(A[b], 1):
            opts = [
                l
                for l in range(1 if a else 33, 62, 2)
                if (64 * b + l) % 3 == 0
                and 64 * a + l not in J
                and 3 <= (64 * b + l) // 3 < 252
                and 64 * a + l not in [192, 193]
            ]
            from itertools import combinations

            def suitable(L, b=b, a=a, n=n):
                C = {(64 * b + l) // 3 for l in L}
                W = {64 * a + l for l in L}
                F = (
                    {64 * v + l + d for l in L for v in A[b][:n] for d in range(3)}
                    | C
                    | {192, 193}
                )
                return W, F - W, C

            opt = [suitable(l) for l in combinations(opts, n)]
            opt = [x for x in opt if not x[0] & x[2]]
            assert opt, (g, b, a, n, J, opts)
            W, F, C = min(
                opt, key=lambda x: len((x[0] | x[1] | J) & set(range(133, 218, 2)))
            )
            cases.append(("z", b, a, W, F, C))
    for b in sorted(A):
        if b < 15:
            continue
        P = A[b][:]
        if b == 29 and 0 in P:
            W = {33, 35, 37, 39}
            assert not W & J
            cases.append(("bits", b, 0, W, cells(47, 53), set()))
            assert 64 * 16 * len(W) - 128 * M - 64 * 32 >= 256
            P.remove(0)
            M += 1
        for n, a in enumerate(P, 1):
            slots = [
                l
                for l in range(1 if a else 33, 64, 2)
                if raw(b, l) and 64 * a + l not in J
            ]
            slots += [l for l in range(60, 64, 2) if b == 15 and a and raw(b, l)]
            required = next(
                k
                for k in range(1, 10)
                if all(
                    4 * (16 * h * k - 128 * M) - 32 * h * (n if h == 128 else 2 * n - 1)
                    >= 256
                    for h in (64, 128)
                )
            )
            assert len(slots) >= required, (g, b, a, n, M, required, slots, J)
            W = {64 * a + l for l in slots[:required]}
            F = {64 * v + l for v in P[: n - 1] for l in slots[:required]}
            cases.append(("raw", b, a, W, F, set()))
        M += len(P)
    return A, J, cases


def check():
    for g in range(16):
        A, J, cases = plans(g)
        assert len(J) == 10
        for j in J:
            for s in range(4):
                for k in range(8):
                    t = 64 * (110 * s // 4) + 8 * j + k
                    assert t // 64 in cells(4, 60) | cells(65, 110)
                    assert not A.get((15808 + 2 * t) // 1024)
        for kind, b, a, W, F, C in cases:
            assert not W & (J | F | cells(0, 32)) and len(W) <= 5
            if kind == "z":
                for c in C:
                    d = 3 * c - 64 * b
                    assert 0 <= d < 62 and 64 * a + d in W
                    assert all(
                        (64 * v + d + e in F)
                        for v in A[b]
                        if v <= a
                        for e in range(3)
                        if v < a or e > 0
                    )
                    assert {c, 192, 193} <= F
                    assert all(
                        i == b
                        or not A[i]
                        or i >= 12
                        or not 64 * i <= 3 * c < 64 * (i + 1)
                        for i in A
                    )
                assert len(C) == len(W)
    for g in range(16):
        for a in range(4, 10):
            H = [i // 10 for i in G(g) if i % 10 == a]
            assert (
                len(H) <= 2
                and sum(t < 12 for t in H) <= 1
                and sum(12 <= t < 15 for t in H) <= 1
            )
    for b in range(15, 30):
        assert sum(raw(b, s) for s in range(64)) >= 4
    for b in range(12):
        assert sum(4 <= c < 252 and 0 <= 3 * c - 64 * b <= 61 for c in range(256)) >= 2
    assert 1792 * 8 + 256 * 6 >= 3 * (4096 + 256)
    assert (
        2 * (4096 * 128 + 4096 * 12 * 2 * 2 + 5 * 128 + 15 * 128 + 100)
        + 32 * 2**68
        + 2**105
        < 2**106
    )


if __name__ == "__main__":
    check()
    print("local cases", sum(len(plans(g)[2]) for g in range(16)))
