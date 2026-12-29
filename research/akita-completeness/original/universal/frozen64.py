from fractions import Fraction as F
from functools import lru_cache
from math import comb

assert __debug__
q = 2**32 - 99
Q = q**4
p = lambda n: F(1, 2**n)
assert 40 * 64 - 191 - 64 - 9 - 64 - 2048 == 184
assert F(2**32, q) ** (4 * 128 + 42 * 128) < F(1001, 1000)
assert all(128 * n - 32 * 128 >= 2048 for n in (48, 64))


@lru_cache(None)
def moment(n, k):
    if n == 0:
        return p(16 * k)
    ans = moment(n - 1, 2 * k)
    if k > 1:
        ans += comb(k, 2) * p(127) * moment(n - 1, k - 1)
    return ans


assert (Q - 1) ** 2 * F(Q - 1, Q - 2) ** 12 * moment(5, 2) * moment(4, 2) < p(316)
assert (1 + 2**12) ** 32 * 7 * q**13 * 32**128 * p(4095) < p(2400)
for i in range(9):
    for v in (0, 1):
        if i >= 7 and v:
            face = range(208, 224) if i == 7 else range(256, 272)
        elif i < 5:
            face = [k for k in range(32, 64) if k >> i & 1 == v]
        elif 32 >> i & 1 == v:
            face = range(32, 48)
        else:
            face = range(64, 80)
        assert len(face) == 16 and all(k >> i & 1 == v for k in face)
        assert sum(len({k >> j & 1 for k in face}) == 2 for j in range(9)) == 4
assert [j for j in range(80, 144) if not (j >> 7 & 1)] == list(range(80, 128))
assert all(not (j >> 8 & 1) for j in range(144, 208))
assert 7 * q**13 * 32**128 * p(1600) < p(540)
end = F(18, Q) * (F(4, Q - 2) / (p(50) - p(64)) + p(270)) + F(144, Q**2)
assert F(1001, 1000) * (2 * p(184) + p(170) + p(1200) + end + 2 * p(1024)) < p(169)
print(
    "frozen prefix, two high Boolean fallback faces, opening and row11 prices checked"
)

from pathlib import Path
from runpy import run_path

geometry = run_path(str(Path(__file__).with_name("late42.py")))
assert not geometry["geometry42"](16) & set(range(1176, 1183))
assert 72 * 7 == 504 and 504 + 672 == 1176 and 80 * 7 == 560
