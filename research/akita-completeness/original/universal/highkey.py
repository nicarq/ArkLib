from itertools import combinations


def layout(j):
    J = range(j, j + 8)
    C = {(512 * r + k) // 3 for k in J for r in range(6)}
    terms = {
        (u, k): divmod(64 * u + k // 8 - 414, 10)
        for u in range(6, 12)
        for k in J
        if 3312 <= 512 * u + k < 5712
    }
    rows = {r for r, b in terms.values()} | {k // 8 for k in J if k < 240}
    V = {(1024 * v + c) // 48 for v in range(12) for c in C} | {
        (1024 * v + c) // 48 for v in rows & set(range(12)) for c in range(1024)
    }
    W = set(range(256)) - V
    return C, terms, rows, W


def cand(j, r, b):
    C, _t, _R, W = layout(j)
    L = {
        c
        for c in range(256)
        if set(range(c * 48, c * 48 + 48)) <= set(range(r * 1024, (r + 1) * 1024))
        and not {k % 1024 for k in range(c * 48, c * 48 + 48)} & C
    }
    H = {151, 152} | set(range(184, 195))
    L -= H
    W -= H

    def bad(c):
        key = 64 * b + 3 * c - 64 * r
        return {(16768 + 11 * key + k) % 256 for k in range(11)}

    def clash(i, v):
        return bool(bad(i) & {v} or bad(v) & {i})

    def rec(S, G):
        if not G:
            return S
        u = max(G, key=lambda v: sum(clash(v, i) for i in G))
        if not any(clash(u, i) for i in G):
            return rec(S | {u}, G - {u})
        return max(
            rec(S, G - {u}),
            rec(S | {u}, {v for v in G - {u} if not clash(u, v)})
            if u not in bad(u)
            else S,
            key=len,
        )

    G = rec(set(), L)
    F = W - set.union(*(bad(c) for c in G))
    return sorted(G), sorted(F)


def plan(j, r, b):
    L, F = cand(j, r, b)
    S = set(F)

    def cols(R):
        return {c for c in S if c * 3 // 64 in R and (3 * c + 2) // 64 in R}

    for n in range(2, 12):
        Y = max((cols(R) for R in combinations(range(12), n)), key=len)
        if len(Y) >= 33:
            piv = (
                sum(
                    (
                        8 * 8
                        - 2
                        * sum(
                            (8 * (256 * 96 + c - 16768) + k) % 11 == 10
                            for k in range(8)
                        )
                    )
                    * 256
                    for c in L
                )
                // 3
            )
            gain = piv - 32 * (512 + 128 * (n + 1)) - 8192
            return gain, n, len(Y), L, Y


def verify(j, r, b, L, F, gain):
    C, t, _R, W = layout(j)
    assert (r, b) in t.values() and b >= 4 and r < 12
    assert set(F) <= W and len(F) >= 33
    assert not (set(F) | set(L)) & ({151, 152} | set(range(184, 195)))
    assert all(
        i // 1024 == r and i % 1024 not in C
        for c in L
        for i in range(c * 48, c * 48 + 48)
    )
    keys = {64 * b + 3 * c - 64 * r for c in L}
    assert min(keys) >= 256 and max(keys) < 640
    assert not {(16768 + 11 * k + h) % 256 for k in keys for h in range(11)} & (
        set(F) | set(L)
    )
    assert min((256 * 96 + c - 16768) // 11 for c in set(F) | set(L)) >= 640
    n = len({i // 1024 for c in set(L) | set(F) for i in range(c * 48, c * 48 + 48)})
    k = (
        sum(
            256 * (6 if (8 * (256 * 96 + c - 16768) + i) % 11 == 10 else 8)
            for c in L
            for i in range(8)
        )
        // 3
    )
    assert k - 32 * (512 + 128 * n + 256) >= gain >= 1706


if __name__ == "__main__":
    assert __debug__
    for j in range(0, 512, 8):
        if 208 <= j < 240:
            continue
        C, t, R, W = layout(j)
        g, r, b, n, m, L, F = max(
            (a, r, b, n, m, L, F)
            for r, b in sorted(set(t.values()))
            if b >= 4 and r < 12
            for a, n, m, L, F in [plan(j, r, b)]
        )
        verify(j, r, b, L, F, g)
        print(j, r, b, g, n, m, len(L))
