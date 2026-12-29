from fractions import Fraction

assert __debug__
D = 2048
q = 2**32 - 99
rho = Fraction(2**32, q)
L = 16768
H = 28032
B = 1408
assert rho ** (2 * D) < 2


def panels(j):
    touched = [
        (c - 15808) // 128 for i in range(60) if 15808 <= (c := j + 512 * i) < 29888
    ]
    raw = [t for t in touched if t >= 65]
    fix = [t for t in touched if t < 65]
    assert len(fix) <= 17
    aligned = [t for t in raw if (256 * t - L) % B == 0]
    assert len(aligned) == 1 and 66 <= aligned[0] <= 108
    rows = aligned + sorted(
        [t for t in raw if t not in aligned], key=lambda t: (t in (65, 109), t)
    )
    assert rows[-2:] == [65, 109] or len(rows) == 11
    return tuple(rows), len(fix)


def groups(a, b):
    assert 0 <= a < b <= 11264
    return set(range(a * 8 // 11, (b * 8 + 10) // 11))


def rawgroups(t, c, n):
    a = 256 * t + c - L
    b = a + n
    if b <= 0:
        return set()
    assert b <= 11264
    return groups(a, b)


def bgroup(r, c, n):
    return groups(B * r + c, B * r + c + n)


def candidates(rows, fix, k, n):
    t = rows[k]
    assert 1 <= k < len(rows)
    ans = []
    for c in range(32, 257 - n):
        if t == 65 and c < 128 or t == 109 and c + n > 128:
            continue
        A = rawgroups(t, c, n)
        if len({g // 8 for g in A}) != 1:
            continue
        other = set.union(*(bgroup(r, c, n) for r in range(8)))
        for u in rows[:k]:
            other |= rawgroups(u, c, n)
        assert not A & other
        others = {g // 8 for g in other}
        assert {g // 8 for g in A}.isdisjoint(others)
        rank = D * n - 2558 - 128 * (fix + k) - 8 * 511
        price = 2 * rank - 128 * 32
        if price >= 250:
            ans.append((len(others) + 1, len(other | A), n, c, price))
    return ans


def tests():
    cases = sorted({panels(j) for j in range(512)})
    assert len(cases) == 4
    for rows, fix in cases:
        t = rows[0]
        r = (256 * t - L) // B
        C = rawgroups(t, 44, 17)
        assert C == bgroup(r, 44, 17) and len(C) == 13
        O = set.union(*(bgroup(i, 44, 17) for i in range(8) if i != r))
        assert len(O) == 7 * 13 and C.isdisjoint(O)
        rank = 17 * 1024 - 2558 - 128 * fix - 7 * 511
        price = (8 * rank - 2 * 13 * 256) // 3 - 32 * (128 + 511)
        assert price >= 250
        print(
            "first", t, "other native rows + target", 16, "groups", 104, "price", price
        )
        for k in range(1, len(rows)):
            ans = candidates(rows, fix, k, 6)
            best = min(ans)
            assert best[0] <= 23 and best[1] <= 93 and best[4] >= 276
            print("next", rows[k], best, "groups min", min(x[1] for x in ans))
    assert 45 * 2 * Fraction(1, 2**250) < Fraction(1, 2**243)


if __name__ == "__main__":
    tests()
