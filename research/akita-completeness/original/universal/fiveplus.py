from fractions import Fraction
from pathlib import Path
from runpy import run_path

atom = run_path(str(Path(__file__).with_name("aperture.py")))["atom"]

assert __debug__
q = 2**32 - 99
assert pow(8, 66, q) != 1
assert 2 * 4096**2 < q
starts = [c for c in range(32, 251) if (256 * 4 + c) % 6 == 0]
assert len(starts) >= 11 and len({c % 11 for c in starts[:11]}) == 11
for t in (4, 28, 52):
    assert all((256 * t + c) % 6 == 0 and (256 * t + c) // 6 < 2560 for c in starts)
for r, t in zip(range(24, 29), range(68, 101, 8)):
    assert {(1024 * r + j - 15808) // 128 for j in range(48)} == {t}
root = 4 * 4096 * 8**64 * atom
minor = 12 * Fraction(5 * 8**9, q) ** 256
grid = Fraction(4096 * 24, 2 ** (512 * (48 - 28)))
assert root + minor + grid + Fraction(1, 2**210) < Fraction(1, 2**156)
print("seven intrinsic increments for arbitrary repeated inputs")
