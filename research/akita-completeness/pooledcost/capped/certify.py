import json
import subprocess
from functools import cache
from itertools import combinations
from math import ceil, prod
from pathlib import Path
from time import monotonic

import opposite as op
from opposite import INPUTS, KEYS, RATES, C, Q, R, cv

CENTRAL = [40, 48, 56, 64, 72, 80, 88]
K = [12, 16, 20, 25, 30, 36, 41, 45, 49, 53, 57, 61]


@cache
def Cbound(f, k):
    return abs(C[16 * ((f * k) % 16)]) + 1


@cache
def mult(h, k, sig, r):
    c = R if k == 0 else min(R, max(Cbound(f, h) for f in ([1, 3] if k == 1 else [2])))
    return Q((1000 + r) * R + (1000 - r) * sig * c, 2000 * R)


@cache
def wave(n, d, h):
    if h == 8:
        return min(
            Q(1),
            sum(
                Q(w, 10000) * (Q(r, 1000) ** n + Q(r, 1000) ** (128 - n))
                for r, w in RATES
            ),
        )
    total = 0
    for r, w in RATES:
        for sign in (-1, 1):
            total += Q(w, 10000) * prod(
                mult(h, k, sign, r) ** v for k, v in enumerate([128 - n - d, n, d])
            )
    return min(Q(1), total)


@cache
def series(j):
    f = [max(0, min(a, 16 - a) ** 2 - j * j) for a in range(16)]
    return [
        Q(
            (2 if h not in [0, 8] else 1)
            * (abs(sum(c * C[16 * ((h * k) % 16)] for k, c in enumerate(f))) + sum(f)),
            16 * R,
        )
        for h in range(9)
    ]


def vector(pair):
    return op.parity(pair), sum(a % 4 == 2 for a in pair)


def det(w, z):
    return w[0] * z[1] - w[1] * z[0]


def diff(w, z):
    return tuple(a - b for a, b in zip(w, z))


sets = sorted(set(map(vector, INPUTS)))
eq = {v: [x for x in INPUTS if vector(x) == v] for v in sets}


def triple(n, d):
    for a, b, c in combinations(sets, 3):
        v, w = diff(a, c), diff(b, c)
        D = det(v, w)
        if not D:
            continue
        u = diff((n, d), (64 * c[0], 64 * c[1]))
        i = Q(det(u, w), D)
        j = Q(det(v, u), D)
        k = 64 - i - j
        if min(i, j, k) < 0:
            continue
        yield tuple((count, z) for count, z in zip((i, j, k), (a, b, c)) if count)


def groups(n, d):
    res = set()
    for u in [d, d + 8]:
        res |= {tuple(sorted(x)) for x in triple(n, u)}
    for a, b in combinations(sets, 2):
        if a[0] < b[0] and 64 * a[0] < n < 64 * b[0]:
            k = Q(n - 64 * a[0], b[0] - a[0])
            m = (64 - k) * a[1] + k * b[1]
            if d <= m <= d + 8:
                res.add(((64 - k, a), (k, b)))
    for v in sets:
        if n == 64 * v[0] and d <= 64 * v[1] <= d + 8:
            res.add(((64, v),))
    assert res
    for z in res:
        assert all(u.denominator == 1 and 0 < u <= 64 for u, v in z)
        assert sum(u for u, v in z) == 64
        assert sum(u * v[0] for u, v in z) == n
        assert d <= sum(u * v[1] for u, v in z) <= d + 8
    return sorted(res)


def labels(n, d):
    a = sorted(CENTRAL, key=lambda h: abs(n - h))[:2]
    return [(h, min(d, 128 - h)) for h in a]


def check():
    for a, b in combinations(sets, 2):
        if a[1] != b[1]:
            for d in range(8, 129, 8):
                u = Q(d - 64 * a[1], b[1] - a[1])
                if 0 <= u <= 64:
                    assert (u * b[0] + (64 - u) * a[0]) % 4 == 0
    for x, y, z in combinations(sets, 3):
        assert abs(det(diff(x, z), diff(y, z))) in (0, 1, 2, 4)
    assert len(INPUTS) == 80 and len(KEYS) == 44
    op.profiles()
    table = {(n, d, t): r for n, d, t, *r in json.loads(Path("pilot.json").read_text())}
    assert set(table) == {
        (n, d, k) for n in CENTRAL for d in range(8, 129 - n, 8) for k in K
    }
    assert all(len(r) == 52 and min(r[:8]) >= 0 for r in table.values())
    return table


def emit(table):
    with open("hist.in", "w") as f:
        for c in range(65):
            for a in INPUTS:
                print(*op.grid(c, a), file=f)
        for n in range(24, 105, 4):
            for d in range(8, 129 - n, 8):
                Z = groups(n, d)
                indexes = set(labels(n, d))
                if n > 24:
                    indexes.update(labels(n - 4, d))
                print(n, d, len(Z), len(indexes) * len(K), file=f)
                for h, j in sorted(indexes):
                    for t in K:
                        print(h, j, t, *map(abs, table[h, j, t][8:]), file=f)
                for group in Z:
                    for count, key in group:
                        print(
                            int(count),
                            len(eq[key]),
                            *[INPUTS.index(x) for x in eq[key]],
                            file=f,
                        )
                    for x in range(3 - len(group)):
                        print(0, 1, 0, file=f)
    with open("hist.in") as f, open("hist.out", "w") as g:
        subprocess.run(["./hist"], stdin=f, stdout=g, check=True)
    Path("hist.in").unlink()


@cache
def power(z, amount):
    return ceil(z**amount * 10**12)


@cache
def fourier(n, d, h):
    W = 10**12
    if h == 0:
        return Q(1)
    if h == 8:
        return wave(n, d, h)
    v = 0
    for r, w in RATES:
        for sig in (-1, 1):
            q = prod(
                power(mult(h, k, sig, r), i) for k, i in enumerate([128 - n - d, n, d])
            )
            v += w * q
    return min(Q(1), Q(v, 10000 * W**3))


def calculate(table):
    m = {(a, b, t): op.intercept(t, r[:8], r[8:]) for (a, b, t), r in table.items()}
    old = json.loads(Path("fine.json").read_text())
    T = cv.curves()
    values = {}
    for line in Path("hist.out").read_text().splitlines():
        n, d, h, j, t, v = map(int, line.split())
        values[n, d, h, j, t] = v
    rows = []
    for n in range(24, 105):
        base = dict(old[n][2])
        for d in range(8, 129 - n, 8):
            l = n // 4 * 4
            cost = base.copy()
            F = []
            for j in range(8):
                v = 224 * sum(b * fourier(n, d, k) for k, b in enumerate(series(j)))
                F.append(min(v, T[j][n]))
                cost[j * j] = min(cost[j * j], ceil(v * 10**6))
            for h, b in labels(l, d):
                for t in K:
                    X = values[l, d, h, b, t]
                    if n > l:
                        X = Q((l + 4 - n) * X + (n - l) * values[l + 4, d, h, b, t], 4)
                    fee = (
                        224 * (m[h, b, t] + X)
                        + sum(u * x for u, x in zip(F, table[h, b, t][:8]))
                    ) / 10**7
                    assert fee >= 0
                    cost[t] = min(ceil(fee * 10**6), cost.get(t, 10**12))
            rows.append([n, d, sorted(cost.items())])
            if n == 64:
                print(
                    n, d, *[round(cost[t] / 224e6, 4) for t in [0, 16, 25, 36, 49, 57]]
                )
    Path("sectors.json").write_text(json.dumps(rows))


if __name__ == "__main__":
    start = monotonic()
    assert __debug__
    table = check()
    emit(table)
    print("angular", round(monotonic() - start, 1), flush=True)
    calculate(table)
    print("sector prices", round(monotonic() - start, 1))
