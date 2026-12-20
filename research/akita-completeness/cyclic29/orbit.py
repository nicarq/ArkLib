from collections import Counter
from itertools import combinations
from math import comb, gcd

Q = 2**32 - 99
PERIODS = (24, 28, 32, 36, 40)
BIT = set(range(153, 184))
LEFT = set(range(53, 128))
RIGHT = set(range(195, 216)) | set(range(224, 256))


def add_pivot(rows, row):
    while row:
        p = max(row)
        if p not in rows:
            inverse = pow(row[p], -1, Q)
            rows[p] = {j: v * inverse % Q for j, v in row.items()}
            return
        factor = row[p]
        for j, v in rows[p].items():
            x = (row.get(j, 0) - factor * v) % Q
            if x:
                row[j] = x
            else:
                row.pop(j, None)


def skew(row, i, j, sign=1):
    if i == j:
        return
    if i < j:
        i, j, sign = j, i, -sign
    x = (row.get((i, j), 0) + sign) % Q
    if x:
        row[i, j] = x
    else:
        row.pop((i, j), None)


def quotient(n, columns, split):
    parent = list(range(n + 11 * (1 + split)))

    def rep(i):
        while i != parent[i]:
            i = parent[i]
        return i

    for c in sorted(columns):
        parent[rep(c % n)] = rep(n + c % 11 + 11 * int(split and c >= 128))
    labels = [rep(i) for i in range(len(parent))]
    order = {j: i for i, (j, _) in enumerate(Counter(labels).most_common())}
    return [order[i] for i in labels]


def exterior_dimension(period, columns, test, jump=False):
    n = 6 * period
    g = gcd(256, n)
    m = n // g
    f = quotient(n, columns, jump)
    rows = {}
    for d in range(m):
        for i, j in combinations(range(g), 2):
            row = {}
            for t in range(m):
                skew(row, f[g * t + i], f[g * ((d - t) % m) + j])
            add_pivot(rows, row)
    base = len(rows)
    points = [
        (f[n + i], f[n + 11 + i]) if jump else (f[i % n], f[n + i % 11]) for i in test
    ]
    for (a, b), (c, d) in combinations(points, 2):
        row = {}
        skew(row, a, c)
        skew(row, a, d, -1)
        skew(row, b, c, -1)
        skew(row, b, d)
        add_pivot(rows, row)
    return len(rows) - base


def rank_certificate(p, a):
    n = 6 * p
    g = gcd(256, n)
    start = 64 * a
    h = range(start + 4, start + 12)
    c = set(range(16, 256)) - set(range(216, 224)) - set(range(start, start + 53))
    assert set(h).isdisjoint(c)
    if a == 0 and p <= 32:
        f = quotient(n, c, False)
        assert all(f[j % n] == f[n + j % 11] for j in h)
        return 0, None
    if a == 0:
        assert LEFT | RIGHT | BIT <= c
        steps = [range(53 - g, 53), range(53 - 2 * g, 53 - g), h]
    elif (p, a) == (28, 2) or p == 36:
        steps = [range(start, start + 8), range(start + 8, start + 12)]
    else:
        steps = [h]
    upper = len(steps)
    jump = None
    if upper >= 2:
        jump = exterior_dimension(p, c, range(11), True)
        assert jump < comb(11, 2)
    for added in steps:
        assert exterior_dimension(p, c, added) == 0
        c.update(added)
    assert set(h) <= c
    return upper, jump


def check_periods():
    for p in PERIODS:
        n = 6 * p
        m = n // gcd(256, n)
        assert len({(256 * i) % n for i in range(60)}) == m
        assert len({i % 11 for i in LEFT}) == 11
        assert len(BIT) - m - 1 > 0
        for j in range(256):
            v = j + 704
            assert 640 <= v < 1408 and v % 11 == j % 11
            assert all(1408 + (i - 1408) % p < 2560 for i in (j, v))
        print(f"period {p}, orbit {m}, bit projection >= {len(BIT) - m - 1}")
        for a in range(4):
            bound, jump = rank_certificate(p, a)
            if a:
                assert bound + int(jump is None) + 1 <= 3
            print(
                f"  output {a}, periodic rank <= {bound}, jump dimension {jump if jump is not None else '-'}"
            )
    assert {(11 * b + d) // 8 for b in range(8) for d in range(4)} == set(range(11))


def margin(cost, paired, guesses):
    if paired is None:
        numerator = (1 << guesses) * 2 * (Q**64 - 1) * 16**cost
    else:
        numerator = (1 << guesses) * (Q**128 * 16**cost + 2 * Q**64 * 256**paired)
    return ((Q - 1) * Q**2048 // numerator).bit_length() - 1


def prices():
    k = 2047 + 5 * 511
    scalar = 4096 + k + 2 * 255
    ordinary = k + 255
    whole = margin(6144 + ordinary, 3072 + ordinary, 0)
    first = margin(scalar, scalar // 2, 16384)
    half = margin(6144 + k + 510, None, 16384)
    assert min(first, half, whole) >= 86
    assert margin(6144 + k + 510, 3072 + k + 510, 16384) < 0
    assert margin(8192 + ordinary, 4096 + ordinary, 0) < 0
    for d in range(4):
        radix = 8 ** (d + 1)
        pieces = 8**d * ((Q + radix - 1) // radix + 2)
        assert pieces**256 * 2**735 < Q**256
    assert 2 ** (31 * 256 + 255) < Q**256
    assert 251 * (
        2 ** (740 - 90) + 2 ** (740 - 200) + 8 * 2 ** (740 - 735) + 4 * 2 ** (740 - 86)
    ) < 250 * 2 ** (740 - 83)
    print(f"margins in bits, whole zero {first}, half zero {half}, other whole {whole}")
    print("block 29 selected loss < 2^-83")


if __name__ == "__main__":
    check_periods()
    prices()
