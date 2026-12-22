import os
from ast import Assign, literal_eval, parse
from fractions import Fraction as F
from pathlib import Path

from obstruction import BANDS, BETA, GAMMA, LEVELS, RATES, G, S, grid

assert __debug__
m = [5, 4, 5, 5]
C = 28672
V = sum(m[i] * RATES[i][4816] for i in BANDS)
A = F(3, 5) * V
assert V == 487061723360 and A < S


def charge(x):
    z = (
        352 * LEVELS[(5 * 4816 + 2 * x + 49) // 50]
        + 160 * LEVELS[(4 * 4816 + 2 * x + 49) // 50]
    )
    return max(0, min(S, z) - A)


x0 = min(x for x in range(C + 1) if charge(x))
assert all(charge(x) * (C - x0) >= (S - A) * max(0, x - x0) for x in range(C + 1))
print("V", V, "x0", x0)
rows = Path("walk.out").read_text().splitlines()
assert len(rows) == 1
for row in rows:
    r, a, j, *v = map(int, row.split())
    assert (r, a) == (12, 4)
    assert j == 1
    p = list(zip(v[::2], v[1::2], strict=True))
    assert sum(x for e, x in p) <= 2**120 and all(x > 0 and 0 <= e <= C for e, x in p)
    mass = F(sum(max(0, e - x0) * x for e, x in p), 2**120 * (C - x0))
    y = mass * (S - A)
    z = GAMMA * (y - BETA * V) / (2 * G)
    print(
        "mass ppb",
        int(mass * 10**9),
        "lower mean",
        int(y),
        "post-credit",
        int(y - BETA * V),
        "lower fee ppb",
        int(z * 10**9),
    )
    print("sum digits support half", grid(True)[4816] > 0)
    print("actual p and residual means", [(RATES[i][4816]) for i in range(4)])

assert (
    int(mass * 10**9) == 4647707 and int(y) == 1021393904 and int(z * 10**9) == 733049
)
assert grid(True)[4816] > 0
x = [4 if u >= 64 or u % 4 == 0 else 0 for u in range(128)]
out = [0] * 128
for k in range(16):
    out[k] = x[4 * k]
    out[k + 64] = x[4 * k + 64]
    for j in range(1, 4):
        a, b = x[4 * k + j], x[4 * k + 64 + 4 - j]
        out[k + 16 * j] = a + b
        out[k + 64 + 16 * (4 - j)] = b - a
assert out == [4] * 128 and sum(q * q for q in out) == 2048
tree = parse((Path(os.environ["SRC"]) / "collective/mixture.py").read_text())
(coeff,) = [
    literal_eval(q.value)
    for q in tree.body
    if isinstance(q, Assign) and q.targets[0].id == "COEFFICIENTS"
]
ref = [
    [379379979, 394630180, 379401844],
    [220185918, 227580744, 220199474],
    [165042150, 174027437, 165055335],
    [158470798, 167215101, 158484524],
]
for i in range(4):
    price = RATES[i][4816]
    for v, b in zip([price, price, F(coeff[i][0], 1000)], ref[i], strict=True):
        assert -40000000 <= v - b <= 0
assert F(3, 5) * 2400 * 40000000 <= G
print("packed entries", len(out), "centered deviation per plane in [-40000000,0]")
