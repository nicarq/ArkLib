from itertools import combinations, product

assert __debug__
p = 2**32 - 99


def reduce(a, n):
    m = [list(t) for t in a]
    r = 0
    cols = []
    for i in range(n):
        b = next((k for k in range(r, len(m)) if m[k][i] % p), None)
        if b is None:
            continue
        m[b], m[r] = m[r], m[b]
        u = pow(m[r][i], -1, p)
        m[r] = [x * u % p for x in m[r]]
        for k in range(len(m)):
            if k != r:
                m[k] = [(x - m[k][i] * y) % p for x, y in zip(m[k], m[r])]
        cols.append(i)
        r += 1
    return m[:r], cols


def test(s):
    n = len(s)
    vec = []
    for a, b, c, d in product(range(3), repeat=4):
        coeff = [0, a, b, c, d, c, b, a]
        m = [[coeff[abs(i - j)] * (1 if i < j else -1) for j in s] for i in s]
        w, col = reduce(m, n)
        if len(w) == n:
            return True
        if len(w) < n - 1:
            continue
        f = next(i for i in range(n) if i not in col)
        row = [0] * n
        row[f] = 1
        for i, r in zip(col, w):
            row[i] = -r[f]
        vec.append(row)
        w, _ = reduce(vec, n)
        if len(w) > n // 2 + 1 or any(sum(bool(x) for x in r) == 1 for r in w):
            return True
    return False


for k in range(1, 9):
    assert all(test(v) for v in combinations(range(8), k))
