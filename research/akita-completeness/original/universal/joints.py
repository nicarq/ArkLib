def geometry(J):
    C = {(512 * r + k) // 3 for k in J for r in range(6)}
    terms = {
        (u, k): divmod(64 * u + k // 8 - 414, 10)
        for u in range(6, 12)
        for k in J
        if 3312 <= 512 * u + k < 5712
    }
    rows = {r for r, b in terms.values()}
    V = {(1024 * v + c) // 48 for v in range(12) for c in C} | {
        (1024 * v + c) // 48 for v in rows & set(range(12)) for c in range(1024)
    }
    W = set(range(256)) - V
    return C, terms, rows, W


def donor(J, r, b):
    C, _t, _R, W = geometry(J)
    tokeep = {i // 8 for i in J if i < 240}
    if set(J) & (set(range(144, 208)) | set(range(240, 272))):
        tokeep = set(range(12))
    L = {c for c in range(256) if c * 3 // 64 == r and (c * 3 + 2) // 64 == r}
    H = {151, 152} | set(range(184, 195))
    L -= H
    W -= H

    def bad(c):
        key = 64 * b + 3 * c - 64 * r
        return {(16768 + 11 * key + k) % 256 for k in range(11)}

    def clash(i, v):
        return bool(bad(i) & {v} or bad(v) & {i})

    def weight(c):
        return (
            (24 - sum((8 * (256 * 96 + c - 16768) + k) % 11 == 10 for k in range(8)))
            * 256
            - 86
            - 512 * sum(i % 1024 in C for i in range(c * 48, c * 48 + 48))
        )

    w = {c: weight(c) for c in L}

    def rec(S, G):
        if not G:
            return S
        u = max(G, key=lambda v: sum(clash(v, i) for i in G))
        if not any(clash(u, i) for i in G):
            return S | G
        return max(
            rec(S, G - {u}),
            rec(S | {u}, {v for v in G - {u} if not clash(u, v)})
            if u not in bad(u)
            else S,
            key=lambda X: sum(w[c] for c in X),
        )

    G = rec(set(), {v for v in L if w[v] > 0})

    def fit(X):
        F = W - set().union(*(bad(c) for c in X))
        rows = sorted(
            [
                {c for c in F if 3 * c // 64 == r and (3 * c + 2) // 64 == r}
                for r in range(12)
            ],
            key=lambda A: (int(not A or min(A) * 3 // 64 not in tokeep), len(A)),
            reverse=True,
        )
        R = set()
        for y in rows:
            R |= y
            if (
                len(R) >= 27
                and 8 * len(R)
                - 2 * max(sum((8 * c + k) % 11 == 10 for c in R) for k in range(11))
                >= 198
            ):
                return (
                    sum(w[c] for c in X)
                    - 32
                    * (
                        512
                        + 128
                        * sum(row in tokeep for row in {r} | {c * 3 // 64 for c in R})
                    )
                    - 4096,
                    X,
                    R,
                )
        return -100000, X, F

    out = fit(G)
    for _ in range(6):
        o = max([fit(G - {x}) for x in G] or [out])
        if o[0] > out[0]:
            out = o
        G = o[1]
        if out[0] > -50000:
            break
    return out


def check(J):
    C, T, _, W = geometry(J)
    terms = set(T.values())
    openings = {i // 8 for i in J if i < 240}
    if J & (set(range(144, 208)) | set(range(240, 272))):
        openings = set(range(30))
    for j in sorted({k // 8 * 8 for k in J}):
        assert set(range(j, j + 8)) <= J
        if 384 <= j < 432 or 464 <= j < 512:
            r = 27 if j < 432 else 28
            assert T[10, j] == (r, 4 + ((j - 384) % 80) // 8)
            assert len(C - set(range(64 if r == 27 else 0))) <= (
                454 if r == 27 else 518
            )
            print(j, 10, T[10, j])
            continue

        def plan(u, r, b):
            price, L, F = donor(J, r, b)
            peers = {d for t, d in terms if t == r and d != b}
            return price - 4096 * len(peers), u, r, b, L, F, peers

        g, u, r, b, L, F, peers = max(
            plan(u, *rb)
            for (u, k), rb in T.items()
            if k == j and rb[0] < 12 and rb[1] >= 4
        )
        assert F <= W and L.isdisjoint(F)
        assert all(3 * c // 64 == (3 * c + 2) // 64 == r for c in L)
        assert not (L | F) & ({151, 152} | set(range(184, 195)))
        assert min((256 * 96 + c - 16768) // 11 for c in L | F) >= 640
        keys = {64 * b + 3 * c - 64 * r for c in L}
        assert min(keys) >= 256 and max(keys) < 640
        assert not {(16768 + 11 * k + h) % 256 for k in keys for h in range(11)} & (
            F | L
        )
        extra = {s + q for s in keys for q in (1, 2)} | {
            s + 64 * (d - b) + q for s in keys for d in peers for q in range(3)
        }
        assert keys.isdisjoint(extra)
        assert (
            8 * len(F)
            - 2 * max(sum((8 * c + k) % 11 == 10 for c in F) for k in range(11))
            >= 198
        )
        k = sum(
            256 * (2 if (8 * (256 * 96 + c - 16768) + h) % 11 == 10 else 3)
            for c in L
            for h in range(8)
        ) - 86 * len(L)
        visible = sum(i % 1024 in C for c in L for i in range(c * 48, c * 48 + 48))
        touched = {i // 1024 for c in L | F for i in range(c * 48, c * 48 + 48)}
        leakage = 512 * visible + 32 * (
            512 + 128 * len(touched & openings) + 128 * len(peers)
        )
        assert k - leakage - 4096 == g and g >= 3000
        print(j, u, (r, b), g)


if __name__ == "__main__":
    assert __debug__
    intervals = [
        {*range(a, b)}
        for a, b in [
            (0, 64),
            (64, 144),
            (144, 176),
            (176, 208),
            (272, 352),
            (352, 464),
            (464, 512),
        ]
    ]
    intervals[3].update(range(240, 272))
    assert set.union(*intervals) == set(range(512)) - set(range(208, 240))
    assert sum(map(len, intervals)) == 480
    for J in intervals:
        check(J)
