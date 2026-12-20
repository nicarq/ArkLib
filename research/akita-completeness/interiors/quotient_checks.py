from collections import Counter
from itertools import combinations, product

from smallfields import matrix, rank


def sizes():
    counts = Counter()
    for k, e in product(range(8), range(3)):
        for s, t in product(range(k + 1), repeat=2):
            if s < t:
                continue
            r = s + t
            g = 2 * k + e - 2 * r
            if g < 1 or r == 0:
                continue
            if r >= 2 and t == 0:
                continue
            if r >= 3:
                assert k >= 3
                if k + e <= 7:
                    counts["mixed singleton"] += 1
                elif r >= 5:
                    assert 3 * (r - 2) >= k + e - 1
                    counts["six copies"] += 1
                elif s == 3:
                    assert (r, t) == (4, 1) and k // 2 + e <= 6
                    counts["larger sign"] += 1
                else:
                    assert r in (3, 4) and s == 2 and t == r - 2
                    counts["two targets"] += 1
            if r <= 2 and g <= 3:
                assert (r == 1 and 2 * k + e <= 5) or (
                    r == 2 and (k == 2 or (k == 3 and e <= 1))
                )
                counts["at most three extra halves"] += 1
            if g == 1 and r < 5:
                assert k == r and e == 1
                if r >= 3:
                    assert k + e <= 5
                counts["one"] += 1
            if g == 2 and 3 <= r < 5:
                assert k + e <= 5 or (k, e, r) == (4, 2, 4)
                counts["two high"] += 1
            if g == 2 and r <= 2:
                assert (k, e, r) in ((3, 0, 2), (2, 0, 1), (1, 2, 1), (2, 2, 2))
                counts["two small"] += 1
    print("terminal sizes by scope", dict(counts))


def copies():
    checks = 0
    for total in range(5, 9):
        for count in range(1, 9):
            for pair in range(1, total - 1):
                if pair + 2 < total and 2 * (pair + 2) <= 2 * count:
                    continue
                assert 3 * pair >= count
                checks += 1
    print("six quotient copies", checks)


def sibling():
    n = 2
    values = list(product(range(5), repeat=n))
    seen = 0
    for a, b in product(values, repeat=2):
        if not any(a + b):
            continue
        A = matrix(a, 2)
        B = matrix(b, -2)
        E = tuple(row + col for row, col in zip(A, B))
        projections = []
        for f in (1, -1):
            Y = tuple(
                tuple(int(i == j) for j in range(n))
                + tuple(f * int(i == j) % 5 for j in range(n))
                for i in range(n)
            )
            projections.append(Y)
        for j in range(1, n + 1):
            for S in combinations(range(n), j):
                both = tuple(Y[i] for Y in projections for i in S)
                assert rank(E + both) >= n + j
                assert any(
                    rank(E + tuple(projections[g][i] for i, g in zip(S, spl))) == n + j
                    for spl in product((0, 1), repeat=j)
                )
        seen += 1
    print("all sibling selections over F5 at degree 2", seen)


def shifts():
    n = 4
    signs = (2, -2)
    count = 0
    for sign in signs:
        for a in product(range(5), repeat=n):
            support = [i for i, x in enumerate(a) if x]
            if len(support) < 2:
                continue
            m = 1
            while len({i % (2 * m) for i in support}) == 1:
                m *= 2
            start = support[0] % m
            adjusted = a[start:] + tuple(x * sign % 5 for x in a[:start])
            A = matrix(adjusted, sign)
            first = [i for i in range(n) if i % (2 * m) < m]
            for flip in (0, 1):
                assert (
                    rank(
                        [tuple(A[i][(j + flip * m) % n] for j in first) for i in first]
                    )
                    == n // 2
                )
            for v in product(range(5), repeat=n // (2 * m)):
                if not any(v):
                    continue
                c = tuple(v[i // (2 * m)] if i % (2 * m) == 0 else 0 for i in range(n))
                C = matrix(c, sign)
                for i, j in product(range(n), repeat=2):
                    if (i in first) != (j in first):
                        assert C[i][j] == 0
                count += 1
    print("two signs split and simultaneous group preservation", count)


if __name__ == "__main__":
    sizes()
    copies()
    sibling()
    shifts()
