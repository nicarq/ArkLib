import json
import subprocess
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement, pairwise, permutations, product
from math import prod
from pathlib import Path

from phasegrid import C, Q, R, exp_minus, up, upper_shape

assert __debug__
S = 224 * 10**6
W = 10**6
D = 10**9
K = [
    x
    for x in combinations_with_replacement(range(9), 4)
    if max(x) > 0 and (x[1] == 0 or x[3] <= 4)
]
G = list(combinations_with_replacement(range(9), 4))
prior = json.loads(Path("fine.json").read_text())
sectors = json.loads(Path("sectors.json").read_text())
hinges = [t for t, z in sectors[0][2] if t < 64]


def rotation(x):
    for _ in range(8):
        yield x
        x = x[1:] + (-x[0],)


@cache
def labels(k):
    return Counter(
        max(rotation(tuple(a * b for a, b in zip(p, s))))
        for p in permutations(k)
        for s in product((-1, 1), repeat=4)
    )


@cache
def vertex(k, p):
    h = sum(prod(C[16 * ((x * y) % 16)] for x, y in zip(p, r)) for r in permutations(k))
    return ((h - 96 * R**3) * D // (24 * R**4), up((h + 96 * R**3) * D, 24 * R**4))


def policies():
    result = defaultdict(list)
    for line in Path("low-witnesses.txt").read_text().splitlines():
        A, B, t, *row = map(int, line.split())
        assert A == 1 and B in (0, 2, 3) and 0 < t < 64
        m = row[: len(hinges)]
        z = row[len(m) :]
        assert len(z) == len(K) and min(m) >= 0 and sum(map(abs, row)) <= 180 * W
        nz = [(i, x) for i, x in enumerate(z) if x]

        def gap(p, t=t, m=m, nz=nz):
            a, b, c, d = p
            v = W * max(0, a * a + b * b + c * c + d * d - 4 * t)
            v -= sum(
                x * (max(0, a * a + d * d - 2 * h) + max(0, b * b + c * c - 2 * h))
                for h, x in zip(hinges, m)
            )
            return v * (D // 4) - sum(x * vertex(K[i], p)[x < 0] for i, x in nz)

        base = max(map(gap, G))
        result[A, B].append((t, m, z, base))
    return result


def levels(A, B):
    h = max(A, B) * 128
    return list(range(0, min(192, h), 4)) + list(range(192, h, 16)) + [h]


def prepare(menu):
    profile = (509, 535, 535, 620, 800)
    assert upper_shape(profile) == 606
    a, b, c, d, e = profile
    assert Q(a, 1000) * (1 + (Q(b * c * d**3 * e * 1000, a**7) - 1) / 112) <= Q(
        533, 1000
    )
    assert exp_minus(383 * 124, 2000)[1] * 10**9 <= R
    assert len(G) == 495
    with open("low.in", "w") as f:
        print(len(K), len(menu), file=f)
        print(
            *(
                min(D, up((1533 * R + 467 * (C[16 * x] + 1)) * D, 2000 * R))
                for x in range(16)
            ),
            file=f,
        )
        for k in K:
            v = labels(k)
            assert sum(v.values()) == 384
            print(len(v), file=f)
            for u, n in v.items():
                print(*u, n, file=f)
        for (A, B), w in menu.items():
            h = levels(A, B)
            print(A, B, len(h), len(w), *h, file=f)
            for t, m, z, base in w:
                print(*map(abs, z), file=f)
    with open("low.in") as f, open("tagged.out", "w") as g:
        audit = subprocess.run(
            ["./certify_low"], stdin=f, stdout=g, stderr=subprocess.PIPE, check=True
        )
        print(audit.stderr.decode(), end="")


def load(menu):
    data = defaultdict(list)
    with open("low.out") as f:
        for ab, w in menu.items():
            x = levels(*ab)
            for t, m, z, base in w:
                a, b, *row = map(int, next(f).split())
                assert (a, b) == ab and len(row) == len(x)
                assert all(r >= s >= 0 for r, s in pairwise(row))
                idx = []
                for i, j, u, v in zip(x, x[1:], row, row[1:]):
                    idx.extend(
                        base + up((j - y) * u + (y - i) * v, j - i) for y in range(i, j)
                    )
                data[ab].append(
                    (
                        t,
                        [(h, x) for h, x in zip(hinges, m) if x],
                        idx + [base + row[-1]],
                    )
                )
        assert not f.read()
    return data


def apply(prices, entries, fine):
    output = []
    improved = 0
    for n, d, lines in entries:
        old = dict(lines)
        z = old.copy()
        for (a, b), w in prices.items():
            T = a * n + b * (0 if fine else d)
            if not T:
                continue
            for t, m, v in w:
                if any(h not in old for h, x in m):
                    continue
                u = up(v[T] * S + D * sum(x * old[h] for h, x in m), W * D)
                assert u >= 0
                z[t] = min(z.get(t, S * (64 - t)), u)
        improved += sum(x < old[t] for t, x in z.items() if t in old)
        output.append([n, d, sorted(z.items())])
        if n == 64 and (fine or d in (8, 16, 24, 32, 40)):
            print(
                "low",
                n,
                d,
                "t=36,41,45,49,53",
                [(t, old[t], z[t]) for t in (36, 41, 45, 49, 53)],
            )
    print("rows", len(entries), "strict prior improvements", improved)
    return output
