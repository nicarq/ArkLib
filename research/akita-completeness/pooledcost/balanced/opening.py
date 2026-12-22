from collections import Counter
from itertools import product
from fractions import Fraction as F
from pathlib import Path
from functools import cache
from hashlib import sha256
import json
import os

assert __debug__

root = Path(os.environ["SRC"])
digest = "dbd8d1cbe48cfd5024a973ed463507739ae2a909f0c505a4b3a7cf4027700d59"
source = Path("levels.json").read_bytes()
assert sha256(source).hexdigest() == digest
c = json.loads(source)
g = c[:2]
for z in c[2:]:
    g.append(max(z, 2 * g[-1] - g[-2]))
assert len(g) == 2851 and c == sorted(c)
assert all(2 * z <= x + y for x, z, y in zip(g, g[1:], g[2:]))
Q = 2**32 - 99
L = 16384
M = 2**70
J = 10**9
RHO = F(2**32, Q) ** 4
EPS = F(9, 2 * Q**2)
BANDS = (80, 160, 32, 240)
BASE = (43344, 38752, 43568, 43344)
GRID = sorted(
    Counter(56 * sum(z * z for z in u) for u in product(range(-8, 8), repeat=4)).items()
)
assert sum(n for _, n in GRID) == 16**4 and GRID[-1][0] == 14336


def intervals():
    previous = F(1)
    for line in Path(__file__).with_name("intervals.txt").read_text().splitlines():
        l, a, b, n = line.split()
        lower, rate = F(l), F(int(n), 10**6)
        assert 0 < lower < previous <= 1 and 0 < rate < 1 and rate**4096 <= lower
        yield lower, previous, rate, int(a), int(b)
        previous = lower
    assert previous == F(1, 65536)


STEP = 50
LIMIT = 120000


def ticks(e):
    i, z = divmod(e + 49, 50)
    if i > 2849:
        z += 50 * (i - 2849)
        i = 2849
    return -(-(50 * g[i] + z * (g[i + 1] - g[i])) * L // (50 * J))


assert ticks(BASE[2] + LIMIT + 14336) < 1100 * L


def base(N, step):
    return -(-((N + 1 if step > 0 else N) * M) // (N if step > 0 else N + 1))


def mul(x, y):
    return -(-x * y // M)


def powers(N):
    @cache
    def val(a):
        if a == 0:
            return M
        if a in [-1, 1]:
            return base(N, a)
        x = val(a // 2)
        return mul(x, x) if a % 2 == 0 else mul(mul(x, x), base(N, 1))

    return val


def gridrow(N, l, b, e, lookup):
    m = ticks(e + 14336)
    if e > b + 60000:
        assert F(1, 5) ** 8 * RHO <= l
        return m + 4 * N
    v = [(ticks(e + u) - m, h) for u, h in GRID]
    total = sum(lookup(z) * w for z, w in v)
    limit = (65536 * M * M) ** 8 * RHO.denominator * l.numerator

    def valid(budget):
        x = total * lookup(m - budget)
        return x**8 * RHO.numerator * l.denominator <= limit

    low, high = -1, m + 4 * N
    while high - low > 1:
        center = (low + high) // 2
        if valid(center):
            high = center
        else:
            low = center
    assert valid(high)
    return high


def quote(i, rate, p):
    N = (L * 100 + rate - 1) // rate if i < 2 else 0
    lookup = powers(N)
    values = []
    for x in range(0, LIMIT + 1, STEP):
        z = BASE[i] + x
        if i < 2:
            value = gridrow(N, p, BASE[i], z, lookup) + 1
        else:
            value = -(-c[min((z + 49) // 50, 2850)] * L // J)
        values.append(value)
    if i < 2:
        assert EPS * (8 * 1100 * L + N) <= 8 * p
    return values


def tables():
    prices = []
    for lower, upper, rate, a, b in intervals():
        rows = [quote(i, r, lower) for i, r in enumerate((a, b, 0, 0))]
        assert all(row == sorted(row) for row in rows)
        print(lower, upper, rate, a, b, *(row[0] for row in rows))
        prices.append(rows)
    data = json.dumps(prices).encode()
    Path("quotes.json").write_bytes(data)
    print("opening table", sha256(data).hexdigest())


if __name__ == "__main__":
    tables()
