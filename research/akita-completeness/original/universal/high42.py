from fractions import Fraction as F
from pathlib import Path
from runpy import run_path

assert __debug__
q = 2**32 - 99
atom = run_path(str(Path(__file__).with_name("aperture.py")))["atom"]
for cols, rows, idx in (
    (
        range(704, 832),
        list(range(15, 23)) + list(range(24, 29)),
        list(range(2, 59, 8)) + list(range(74, 107, 8)),
    ),
    (range(576, 704), list(range(15, 29)), list(range(1, 106, 8))),
):
    for r, t in zip(rows, idx, strict=True):
        assert {(1024 * r + j - 15808) // 128 for j in cols} == {t}
    hits = {
        (r, (1024 * r + j) // 48)
        for j in cols
        for r in range(12)
        if (1024 * r + j) // 48 in range(129, 141)
    }
    assert hits == ({(6, 140)} if min(cols) == 576 else set())
starts = [j for j in range(32, 251) if (256 * 2 + j) % 6 == 0]
assert all((256 * t + j) % 6 == 0 for t in (2, 26, 50) for j in starts)
assert len({j % 11 for j in starts}) == 11
assert 34 * 256 >= 1408 * 6
assert all((256 * 65 + j >= 16768) == (j >= 128) for j in range(256))
assert len({j % 11 for j in range(32, 128)}) == 11
assert (29952 - 29 * 1024) < 432
assert 4 * (64 * (128 - 28) - 4095) - 2048 == 7172
assert 64 * (128 - 29) - 4095 - 2048 == 193
assert F(2**32, q) ** (5 * 2048) < 2
assert F(2**32, q) ** 512 < F(1001, 1000)
root = 4 * 4096 * 8**64 * atom
minor = 12 * F(5 * 8**9, q) ** 256
raw = 2 * 6 * 6 * 4096 * 2 * F(1, 2 ** (7172 - 6144))
last = F(1, 2**3066) + 2 * 6 * F(1001, 1000) * F(1, 2**193)
assert root + minor + raw + last < F(1, 2**155)
print("42 high products through all earlier observations")
