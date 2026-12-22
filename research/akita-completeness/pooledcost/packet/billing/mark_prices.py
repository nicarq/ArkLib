import json
import os
import sys
from fractions import Fraction as Q
from functools import cache
from math import ceil
from pathlib import Path

assert __debug__
SRC = Path(os.environ["SRC"])
sys.path.insert(0, str(SRC / "lowcost"))
from tailsingle import dot, error, evaluate, numerator, orthogonal, poly

P = [
    Q(x)
    for x in (
        "1",
        "0.9",
        "0.75",
        "0.5",
        "0.25",
        "0.1",
        "0.05",
        "0.025",
        "0.01",
        "0.005",
        "0.002",
        "0.001",
        "1e-4",
        "1e-5",
        "1e-6",
        "1e-7",
        "1e-8",
        "1e-9",
        "1e-12",
        "1e-15",
    )
]
NAMES = ["T1", "B1", "T0"]


@cache
def expense(w, k):
    x = dot(w, w)
    e = 0
    for i in range(2 * len(w) - 1):
        c = sum(w[j] * w[i - j] for j in range(len(w)) if 0 <= i - j < len(w))
        e += abs(c) * error(i, 4 if k == 2 else -1)
    return Q(x) + (4 if k == 1 else 1) * e


@cache
def kern(d, x):
    a = [Q(0)] * (d + 1)
    for j in range(d + 1):
        q = orthogonal(j)
        h = evaluate(q, x) / dot(q, q)
        for i, z in enumerate(q):
            a[i] += z * h
    assert a[d] != 0
    return tuple(round(y / a[d] * 10**9) for y in a)


def choose(n, p, k):
    w = tuple(poly(n)[0])
    assert k == 1 or expense(w, k) == numerator(n, 4 if k == 2 else -1)
    vals = []
    for r in range(3):
        cost = expense(w, k)
        u = 9520
        if evaluate(w, u) ** 2 * p < cost:
            break
        lo = 0
        while u - lo > 1:
            a = (lo + u) // 2
            if evaluate(w, a) > 0 and evaluate(w, a) ** 2 * p >= cost:
                u = a
            else:
                lo = a
        z = evaluate(w, u) ** 2 - evaluate(w, u - 1) ** 2
        if z <= 0:
            break
        b0 = max(0, (u - 1) * z - evaluate(w, u - 1) ** 2)
        vals.append((Q(b0, z) * p + cost / z, b0, z, w, n, r))
        w = kern(n, u)
    return vals


@cache
def certify(w, z):
    return max(0, max(i * z - evaluate(w, i) ** 2 for i in range(1, 9521)))


def price(p, k):
    top = (9520 * p, 9520, 1, (0,), 0, 0)
    options = sorted(q for d in range(1, 9) for q in choose(d, p, k))
    for v, b, z, w, n, r in options:
        if v >= top[0]:
            break
        c = certify(w, z)
        assert c >= b
        top = min(top, (Q(c, z) * p + expense(w, k) / z, c, z, w, n, r))
    return top


def build():
    results = []
    for p in P:
        row = [price(p, k) for k in range(3)]
        print(p, *[(ceil(z / p), n, r) for z, b, d, w, n, r in row], flush=True)
        results.append([[b, d, w] for z, b, d, w, n, r in row])
    Path("mark-rules.json").write_text(json.dumps(results))


def verify():
    result = []
    checks = 0
    for p, row in zip(P, json.loads(Path("mark-rules.json").read_text()), strict=True):
        layer = []
        for k, (b, z, w) in enumerate(row):
            assert 0 <= b <= 9520 * z and z > 0 and 0 < len(w) <= 9
            for i in range(b // z + 1, 9521):
                assert evaluate(w, i) ** 2 >= i * z - b
                checks += 1
            layer.append((4816 + Q(b, z), expense(tuple(w), k) / z))
        result.append(layer)
    print("marked polynomial checks", checks)
    return result


if __name__ == "__main__":
    build()
    verify()
