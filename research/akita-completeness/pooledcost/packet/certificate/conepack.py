import json
import os
import sys
from contextlib import ExitStack
from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement, pairwise
from math import comb, factorial
from pathlib import Path

from quarter import cap, up

assert __debug__

F = Q(246, 1000)


def verify():
    left = 2**98
    layers = []
    for k in range(31, 0, -1):
        if not left:
            break
        n = max(i for i in range(k, 129) if comb(i, k) <= left)
        left -= comb(n, k)
        layers.append((n, k))
    assert left == 0
    for h in range(1, 32):
        p = Q(sum(comb(n - h, k - h) for n, k in layers if k >= h), 2**98)
        assert p <= F**h
    a = F / 2
    b = F * (1 - 3 * F) / 24
    for j in range(1, 32):
        assert sum(
            a ** (j - 2 * i) * b**i / (factorial(j - 2 * i) * factorial(i))
            for i in range(j // 2 + 1)
        ) >= F / factorial(2 * j)


@cache
def raw(t):
    return [
        (x, y, z, d, sum(a * a for a in [x, y, z, d]) - 2 * t)
        for x, y in combinations_with_replacement(range(9), 2)
        for z, d in combinations_with_replacement(range(9), 2)
        if x * x + y * y + z * z + d * d > 2 * t
    ]


@cache
def targets(t, u, v):
    q = {}
    for x, y, z, d, c in raw(t):
        T = u * (max(0, 16 * x - 8) + max(0, 16 * y - 8)) + v * (
            max(0, 16 * z - 8) + max(0, 16 * d - 8)
        )
        if T == 0:
            return []
        if c > q.get(T, 0):
            q[T] = c
    best = 0
    a = []
    for T, c in sorted(q.items()):
        if c > best:
            a.append((T, c))
            best = c
    return a


S = 224000000
T = list(range(76, 128, 4))
B = 14
directions = [
    (1, 0),
    (1, 1),
    (2, 1),
    (3, 1),
    (4, 1),
    (5, 1),
    (5, 2),
    (3, 2),
    (4, 3),
    (1, 2),
]


@cache
def props(u, v):
    z = 2 * u * v + v * v - u * u
    g = 2 * (u * u + v * v)
    K = cap((u, v, v, u))
    m = []
    for j in range(1, B + 1):
        h = []
        for t in T:
            C = targets(t, u, v)
            if not C:
                continue
            q = max(Q(c, 2 * d ** (2 * j)) for d, c in C)
            h.append((t // 4, q.numerator * 4 * S, q.denominator * 500**j))
        m.append(h)
    return g, z, K, m


@cache
def moment_int(E, K):
    a = [1]
    A = 123 * E
    B4 = 123 * 131 * K * K * E
    for j in range(1, B + 1):
        a.append(
            (2 * j - 1) * A * a[-1] + (comb(2 * j - 1, 3) * B4 * a[-2] if j > 1 else 0)
        )
    return a[1:]


def get(U, r, s):
    best = [128 * S] * 32
    for u, v in directions:
        g, z, K, params = props(u, v)
        E = up(U * (1000 * g + 2 * max(r * z, s * z)), 1000)
        for M, H in zip(moment_int(E, K), params):
            for t, p, q in H:
                if M * p < q * best[t]:
                    best[t] = (M * p + q - 1) // q
    return best


def convex(w):
    g = []
    for i, v in enumerate(w + [0]):
        while len(g) > 1:
            a, b = g[-2:]
            if (w[b] - w[a]) * (i - b) < (v - w[b]) * (b - a):
                break
            g.pop()
        g.append(i)
    assert g[0] == 0 and g[-1] == 32
    z = w + [0]
    return [
        up(z[a] * (b - i) + z[b] * (i - a), b - a)
        for a, b in pairwise(g)
        for i in range(a, b)
    ]


def combine(paths):
    base = json.loads((Path(os.environ["CARRY"]) / "bands.json").read_text())[-1][2]
    verify()
    scalar = {
        (u, v): z + [128 * S] * (32 - len(z))
        for u, v, z in json.loads(Path("scalar.json").read_text())
    }
    ans = []
    tar = []
    with open("joined.txt", "w") as f, ExitStack() as files:
        handles = [files.enter_context(open(path)) for path in paths]
        for j, lines in enumerate(zip(*handles, strict=True)):
            p = [list(map(int, line.split())) for line in lines]
            u, v, r, s = p[0][:4]
            assert all(q[:4] == [u, v, r, s] for q in p)
            choices = [base, scalar[u, v]] + [q[4:] for q in p]
            if v <= 20000:
                plus = get(v, r, s)
                minus = get(v, -s, -r)
                choices.append([x + y for x, y in zip(plus, minus)])
            w = convex(list(map(min, zip(*choices))))
            assert len(w) == 32 and all(x >= 0 for x in w)
            print(u, v, r, s, *w, file=f)
            ans.append(([u, v, r, s], w))
            if j % 100 == 0:
                moment_int.cache_clear()
    for i, b in enumerate(base):
        z, key = max((w[i], k) for k, w in ans)
        tar.append(z)
        print(4 * i, b, z, round(z / S, 6), key)
    Path("bands.json").write_text(json.dumps([[0, 430081, tar]]))


if __name__ == "__main__":
    combine(sys.argv[1:])
