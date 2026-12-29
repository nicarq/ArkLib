import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("enable assertions")
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from itertools import combinations, product

import tilted as t


def check(d, w):
    t.D = d
    t.W = w
    t.deriv.cache_clear()
    t.pair.cache_clear()
    poly = [(-1) ** i * (i + 1) for i in range(d)]
    gram, _ = t.gram(poly, 1, t.radial(d - 1))
    expected = [[0] * (d // 2 - 1) for _ in range(d // 2 - 1)]
    for support in combinations(range(d), w):
        for signs in product([1, -1], repeat=w):
            v = dict(zip(support, signs))

            def entry(j, v=v):
                return v.get(j % d, 0) * (1 - 2 * ((j // d) % 2))

            u = [sum(v[j] * entry(j + k) for j in support) for k in range(d)]
            nonzero = [k for k in range(d) if u[k]]
            power = [0] * d
            for coef in poly[::-1]:
                power = [
                    sum(
                        u[k] * power[(i - k) % d] * (1 if i >= k else -1)
                        for k in nonzero
                    )
                    for i in range(d)
                ]
                power[0] += coef
            for i in range(1, d // 2):
                for j in range(1, d // 2):
                    expected[i - 1][j - 1] += power[0] * u[i] * u[j]
    assert expected == [[n * 2**w for n in row] for row in gram], (expected, gram)
    print("Exhaustive check passed", d, w)


for args in [(8, 3), (8, 5), (16, 3)]:
    check(*args)
