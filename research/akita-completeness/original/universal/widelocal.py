from fractions import Fraction

assert __debug__
q = 2**32 - 99
donors = {77, 78, 79, 80, 96, 101, 102}
for r in range(12):
    W = {j for j in range(39, 64) if (64 * r + j) % 3 == 0}
    cols = {(64 * r + j) // 3 for j in W}
    assert len(cols) == len(W) >= 8
    assert not cols & {(64 * v + j) // 3 for j in W for v in range(12) if v != r}
    assert not set(range(129, 141)) & {(64 * v + j) // 3 for j in W for v in range(12)}
    assert not donors & {(64 * v + j - 988) // 8 for v in range(23, 29) for j in W}
    assert not donors & {64 + j // 2 for j in W}
    assert all(256 <= (256 * t + c - 16768) // 11 < 1024 for t in donors for c in cols)
    bits = 0
    for j in W:
        for i in range(16):
            k = 1024 * 29 + 16 * j + i
            assert k >= 30128
            if k in range(30448, 30464) or k in range(30528, 30536):
                bits += 512
            elif k < 30536:
                bits += 128
    assert bits == [10240, 14336, 12288][r % 3]
    assert 7200 * len(W) - bits - 29 * 512 - 2048 - 8 * 2558 >= 5904
    assert 7200 * len(W) - bits - 29 * 512 - 2048 - 8 * 3200 >= 768
    print(r, sorted(W), bits)
assert 17 * 512 + 2048 + 8 * 2558 == 31216
assert q**1024 > 2 ** (17 * 512 + 2048 + 8 * 2700 + 400)
assert Fraction(1, 2**737) + Fraction(2, 2**178) + Fraction(2**30, 2**400) < Fraction(
    1, 2**176
)
