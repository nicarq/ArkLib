from fractions import Fraction as F
from math import comb
from pathlib import Path
from runpy import run_path

assert __debug__
at = lambda f: run_path(str(Path(__file__).with_name(f + ".py")))
atom = at("aperture")["atom"]
geometry = at("swaporder")
trial, slot = geometry["trial"], geometry["slot"]
q = 2**32 - 99
assert pow(q, 1024, 11) != 1 and 9 * 32**2 < q
for t in (28, 29, 30):
    assert 256 * 6 <= 256 * t and 256 * (t + 1) <= 1408 * 6
for t in range(4, 61):
    s = min(22, 16 + (t - 4) // 8)
    cells = [j for j in range(1024) if (1024 * s + j - 15808) // 128 == t]
    assert len(cells) == (64 if t % 8 == 4 else 128)
    affected = {(1024 * r + j) // 48 for j in cells for r in range(10)} & set(
        range(129, 141)
    )
    assert len(affected) <= (1 if len(cells) == 64 else 4)
    assert all(
        r == 6 for j in cells for r in range(10) if (1024 * r + j) // 48 in affected
    )
partial = {}
for i in range(256):
    a = set(range(6 * i, 6 * i + 6))
    if a & set(range(1024, 1536)) and len({j // 256 for j in a}) > 1:
        partial[i] = {j % 256 for j in a if j >= 1024}
assert partial == {170: {0, 1}, 213: {254, 255, 0, 1, 2, 3}}
for donor, b, bands, low, high in (
    (16, 5, range(6, 10), 32, 64),
    (17, 5, range(3, 9), 88, 136),
    (18, 6, range(3, 10), 168, 224),
):
    reserve = trial(26, 7, 2, 9, donor, b)
    assert len(reserve) in (1420, 1532)
    assert set.union(*(slot(9, donor, j) for j in bands)) == set(range(low, high))
    assert all(512 <= j < 4096 for j in reserve)
for r, s in ((6, 1), (7, 8), (8, 15), (10, 27)):
    assert set.union(*(slot(r, s, j) for j in range(5))) <= set(range(272, 464))
assert (136 - 1 - 84) // 7 == 7
assert 88 * 64 - 255 - 128 - 128 - 2048 > 3000
assert all(4 * (48 * 64 * s - 255 - 128 - 128) - 2048 * s > 7000 for s in (1, 2))
d = 640
for _ in range(18):
    d = 5 * d // 6
assert d == 22
assert 32 - 5 - 1 >= 19 + 7
cost = F(comb(19, 2) * 25, 2**256) + F(q**22, 2**896)
assert 2 * 16 * cost < F(1, 2**185)
intrinsic = F(1, 2**156) + F(1, 2**157) + 4096 * (1 + 2 * 8**64) * atom + F(1, 2**240)
assert intrinsic < F(1, 2**153)
print("all repeated-block intrinsic increments checked")
