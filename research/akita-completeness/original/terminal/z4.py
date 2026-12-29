from itertools import combinations
from math import comb, log2

from projective import F, alpha, density, root, shell

assert __debug__
cost = F()


def value(i, r, j):
    x = 256 * i + 64 * r + j - 1108
    if x < 0:
        return 0
    return 0 if x // 7 % 8 < 2 else 2 if x % 7 == 6 else 5


for m in (4, 2):
    w = F()
    for k in range(1, m + 1):
        for rows in ((5,), (4,), (4, 5)) if m == 4 else ((5,), (6,), (5, 6)):
            a = []
            for num in range(k, m + 1):
                for rs in combinations(range(m), num):
                    if m == 4 and max(rs) < 2:
                        continue
                    cols = []
                    for j in range(6 if m == 2 else 5, 64):
                        vs = [[value(i, r, j) for r in rs] for i in rows]
                        h = max(
                            max(min(row) for row in vs) * ((64 + k - 1) // k),
                            max(min(y) for y in zip(*vs)) * 4,
                        )
                        if h:
                            cols.append(h)
                    t = F(
                        comb(m + 1, k + 1)
                        * sum(comb(len(cols), h) for h in range(k * num)),
                        2 ** sum(sorted(cols, reverse=True)[k * num - 1 :]),
                    )
                    if len(rows) == 1:
                        t /= shell**k
                    w += t
                    a.append((log2(t.denominator) - log2(t.numerator), rs))
            print(m, k, rows, min(a))
    cost += (
        2
        * density
        / alpha**2
        * (F(2 * comb(116, 3) * 9**15, shell**2) + root(w, m + 1))
    )
print(-log2(cost))
assert cost * 2**143 < 1
