from collections import Counter
from itertools import product


def rank(rows):
    choices = {}
    for row in rows:
        for j in range(len(row)):
            x = row[j]
            if not x:
                continue
            if j not in choices:
                choices[j] = tuple((v * pow(x, -1, 5)) % 5 for v in row)
                break
            row = tuple((u - x * v) % 5 for u, v in zip(row, choices[j]))
    return len(choices)


def shifted(poly, j, sign):
    n = len(poly)
    return tuple((poly[(k - j) % n] * (sign if k < j else 1)) % 5 for k in range(n))


def matrix(poly, sign):
    return tuple(zip(*(shifted(poly, j, sign) for j in range(len(poly)))))


def combine(A, B, flip):
    return tuple(
        tuple((x + flip * y) % 5 for x, y in zip(row, col)) for row, col in zip(A, B)
    )


def inverse_row(poly, sign):
    n = len(poly)
    original = matrix(poly, sign)
    for f in product(range(5), repeat=n):
        result = tuple(sum(x * y for x, y in zip(f, row)) % 5 for row in original)
        if result == (1,) + (0,) * (n - 1):
            return f
    raise ValueError(poly)


def multiply(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] = (out[i + j] + x * y) % 5
    return out


def relation(A, B, r):
    for b in product(range(5), repeat=r + 1):
        if not any(b):
            continue
        a = tuple(sum(x * y for x, y in zip(b, row)) % 5 for row in A)
        other = tuple(sum(x * y for x, y in zip(b, row)) % 5 for row in B)
        if a == other and not any(a[r + 1 :]):
            return a[: r + 1], b
    raise ValueError((A, B, r))


def pivot_projection(A, B, r):
    n = len(A)
    diff = combine(A, B, -1)
    assert rank(diff) == r
    if r == n:
        return
    _, b = relation(A, B, r)
    j = next(i for i, c in enumerate(b) if c)
    slots = diff[: r - j] + diff[n - j :]
    assert len(slots) == r and rank(slots) == r
    for column in zip(*diff):
        assert not any(multiply(b, column)[r:n])


def check(n):
    values = list(product(range(5), repeat=n))[1:]
    left = [(matrix(t, 2), matrix(inverse_row(t, 2), 2)) for t in values]
    right = [(matrix(t, -2), matrix(inverse_row(t, -2), -2)) for t in values]
    counts = Counter()
    for i, (A, C) in enumerate(left):
        for j, (B, D) in enumerate(right):
            if n > 2 and not (i < 4 or j < 4 or (i * 97 + j) % 79 == 3):
                continue
            P, T = combine(A, B, 1), combine(A, B, -1)
            p, r = rank(P), rank(T)
            assert p + r >= n
            pivot_projection(C, D, r)
            pivot_projection(C, tuple(tuple(-x % 5 for x in row) for row in D), p)
            counts[p, r] += 1
            if p < n and r < n:
                a, b = relation(A, tuple(tuple(-x % 5 for x in row) for row in B), p)
                c, d = relation(A, B, r)
                ad, bc = multiply(a, d), multiply(b, c)
                assert any(ad) and any(bc)
                for flip, s in [(-1, 2), (1, -2)]:
                    polynomial = [(x + flip * y) % 5 for x, y in zip(ad, bc)]
                    assert all(
                        (
                            polynomial[k]
                            + s * (polynomial[k + n] if k + n < len(polynomial) else 0)
                        )
                        % 5
                        == 0
                        for k in range(n)
                    )
    print(
        "degree",
        n,
        "pairs",
        sum(counts.values()),
        "both deficient",
        sum(c for (p, r), c in counts.items() if max(p, r) < n),
        "rank table",
        dict(sorted(counts.items())),
    )


if __name__ == "__main__":
    for n in (2, 4):
        check(n)
