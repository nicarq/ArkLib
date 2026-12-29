from fractions import Fraction as F

assert __debug__
q = 2**32 - 99
assert 1792 * 256 == 224 * 2048
assert set(range(11)) == {j % 11 for j in range(224, 256)}
for a in range(11, 27):
    assert 66 <= 55 + a < 82 + a <= 108
assert (82 - 55) % 11
for h in range(8):
    assert len({(55 + j // 8) % 11 for j in range(88, 168) if j % 8 == h}) == 10
assert 33 * 256 == 1408 * 6
assert F(2**32, q) ** (11 * 2048) < 2
for g, p in ((2047, 62), (4095, 36)):
    for s in (1, 2):
        rank = (80 - p) * 1024 * s - 4605
        margin = (8 // s) * rank - 32 * (g + 256 * s)
        print(g, p, s, margin)
        assert margin > 36000
