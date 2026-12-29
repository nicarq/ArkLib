import json
from collections import defaultdict
from math import comb, gcd
from pathlib import Path


def model(i):
    return json.loads(Path(__file__).with_name("oscores.json").read_text())[i]


def moments(i, n):
    m, c = model(i)
    a = {}
    assert n * max(abs(r) for r, b, v in c) < 500
    assert 2 * n * max(abs(b) for r, b, v in c) < 1000
    if i == 3:
        assert all(b == 0 for r, b, v in c)
    if i in (1, 2):
        h = 16 ** (i + 1)
        assert n * max(abs(r) for r, b, v in c) < h
        assert n * max(abs(r * (2**32 // h) + b) for r, b, v in c) < 2**32 - 99
    for r, b, v in c:
        if i == 0:
            r, b = 3 * r + 16 * b, 0
        for h in [1, -1]:
            k = h * (r + 1000 * b)
            a[k] = a.get(k, 0) + v
    assert 0 not in a
    z = [1]
    f = {0: 1}
    for j in range(n // 2):
        g = defaultdict(int)
        for p, x in a.items():
            for q, y in f.items():
                g[p + q] += x * y
        z += [
            sum(t * g.get(k, 0) for k, t in f.items()),
            sum(t * t for t in g.values()),
        ]
        f = g
    v = [1]
    for u in [1] * 32 + [2] * 96:
        v = [
            sum(
                comb(i, j) * k * z[i - j] * u ** (i - j)
                for j, k in enumerate(v[: i + 1])
            )
            for i in range(n + 1)
        ]
    return v, 224 * sum(map(abs, a.values())), 448 * m


def simp(p):
    a = gcd(*p)
    return [x // a for x in p]


def ortho(v):
    p = [[1]]

    def inner(a, b, t=0):
        return sum(
            x * y * v[i + j + t] for i, x in enumerate(a) for j, y in enumerate(b)
        )

    for j in range(len(v) // 2):
        y = [0] + p[-1]
        for c in p[-2:]:
            g = inner(c, c)
            h = inner(c, y)
            y = simp([a * g - b * h for a, b in zip(y, c + [0, 0])])
        assert all(not inner(c, y) for c in p)
        p.append(y)
    return [(c, inner(c, c)) for c in p]


def fit(v, w, m, t):
    from ocert import shift

    y = 2000 * t - m
    best = (0, 0)
    for i, (c, g) in enumerate(v):
        x = shift(c, y)
        if min(x) < 0 or x[0] <= 0:
            continue
        z = sum(abs(a) * w**j for j, a in enumerate(c))
        q = (x[0] ** 2 * 2**124) // (g * 2**124 + z * z)
        best = max(best, (q.bit_length() - 1, i))
    return best


def check():
    from ovalidate import valid

    for i, n in ((0, 36), (1, 34), (2, 46), (3, 46)):
        a, b = valid(i)
        assert a > b
        print(i, a, b, flush=True)
        v, w, m = moments(i, n)
        u = ortho(v)
        print(
            i,
            [fit(u, w, m, t) for t in (9000, 10000, 11000, 12000, 13000, 14000)],
            flush=True,
        )


if __name__ == "__main__":
    check()
