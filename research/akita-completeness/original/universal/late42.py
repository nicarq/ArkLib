from fractions import Fraction as F
from functools import lru_cache
from math import comb
from pathlib import Path
from runpy import run_path

assert __debug__
geometry = run_path(str(Path(__file__).with_name("swaporder.py")))
ext, slot, raw = (geometry[s] for s in ["ext", "slot", "raw"])


def reserve(s, m, a, b, c, d):
    paired = set(range(560, 566)) | set(range(1232, 1238))
    used = paired | raw(c, d) | ext(slot(10, c, d))
    if len(used) != 76:
        return
    for r, t, j in (
        (10, 27, b),
        (11, 29, a),
        (8, 15, 0),
        (9, s, m),
        (7, 8, 5),
        (6, 1, 0),
    ):
        active = ext(slot(r, t, j))
        if len(active) != 56 or active & used:
            return
        if r >= 10:
            used.update(active)
        else:
            for i in range(23):
                used.update(ext(slot(r, i, j)))
    return used


def geometry42(s):
    return reserve(s, 6 if s in (18, 19, 21) else 5, 4, 6, 25, 7)


for s in range(16, 23):
    cells = geometry42(s)
    assert len(cells) == (1356 if s in (18, 19, 21) else 1468)
    assert min(cells) >= 512 and max(cells) < 4096
assert set.union(*(slot(10, 27, b) for b in range(4, 10))) == set(range(384, 432))
assert set.union(*(slot(11, 29, b) for b in range(4, 10))) == set(range(32, 80))
assert 4 * (48 * 64 - 255 - 128 - 10 * 128) - 2048 > 3000
high = {2400 + j for s in range(23, 30) for b in range(4, 10) for j in raw(s, b)}
assert len(high) == 336 and min(high) >= 4240 and max(high) < 4800
assert 4 * (336 * 64 - 4095 - 30 * 128) - 4096 > 49000
q = 2**32 - 99
Q = q**4


@lru_cache(None)
def moment(n, k, l):
    if n == 0:
        return F(1, 2 ** (l * k))
    ans = moment(n - 1, 2 * k, l)
    if k > 1:
        ans += F(comb(k, 2), 2**127) * moment(n - 1, k - 1, l)
    return ans


for n, l in ((5, 16), (7, 4)):
    assert (Q - 1) * F(Q - 1, Q - 2) ** 8 * moment(n, 2, l) < F(1, 2**189)
assert (1 + F(1, 64)) ** 32 < 2
print("high42 through T3 and D3, reserve 1356 or 1468")
