from fractions import Fraction as F
from itertools import product

assert __debug__
q = 2**32 - 99
L = {j for j in range(16, 256) if j % 64 < 60 and not 26 <= j < 30}
S = L - set(range(40, 88)) - set(range(216, 224))
assert len(S) == 168
for choice in product((-1, 0, 1), repeat=4):
    H = {h + 4 * v for h, v in enumerate(choice) if v >= 0}
    Y = {h ^ 4 for h in H}
    assert H.isdisjoint(Y)
    for b in range(4):
        J = {j for j in S if j // 64 == b and j % 8 in H}
        C = {j for j in S if j % 8 not in H | Y}
        for j in J | C:
            assert 55 + j // 8 not in range(60, 66)
            assert 82 + j // 8 != 109 and j % 8 not in Y
            for r in range(24, 29):
                i = 64 * r + j % 64 - 988
                assert 66 <= i // 8 <= 108 and ((i % 8 in Y) == (j in J))
        if H == {0, 1, 6}:
            assert len(J) >= 9 and len(C) == 42
        if H == {0, 1, 6, 7}:
            assert len(J) >= 12
for n, d in ((6, 460), (9, 1228), (12, 1996)):
    for s in (1, 2):
        assert (8 // s) * (n * 1024 * s - 1022 - 15 * 128) - 32 * (
            d + 5 * 64 * s
        ) >= 640
for s in (1, 2):
    assert (8 // s) * (8 * 1024 * s) - 32 * (2048 - 148 + 64 * s) >= 640
    assert (8 // s) * (8 * 1024 * s - 1022 - 23 * 128) - 32 * (
        2048 - 1076 + 64 * s
    ) >= 640
    assert 104 * 64 * s - 1022 - 24 * 128 - 2048 * s >= 514
    assert 128 * 64 * s - 1022 - 27 * 128 - 2048 * s >= 1600
assert F(2**18, 2**514) < F(1, 2**495)
assert F(1, 2**155) + F(1, 2**495) + F(1, 2**3066) + F(2**14, 2**2100) < F(1, 2**154)
print("active sign alternatives, 80 offset choices and margins checked")
