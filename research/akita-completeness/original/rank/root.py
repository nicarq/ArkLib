from fractions import Fraction as F

q = 2**32 - 99
D = 2048
exponents = [t for k in range(0, (64 - 41) * 32 + 1, 32) for t in [k, k + 1] if t]
assert len(exponents) == 47 and len(set(exponents)) == 47
assert 2560 - 1024 - len(exponents) == 1489
assert max(128**i for i in range(5)) < q // 2
assert 1 + 128 + 128**2 + 128**3 + 128**4 < q // 2
assert 1408 * 8 == 11264
assert 640 * 8 == 5120
eligible = 11264 - 5120 - 511 * 11
assert eligible == 523
assert eligible - eligible // 11 >= 420
assert 5120 % 11 == 5
assert eligible - 11 - eligible // 11 >= 420
assert 2 * 1024 * 2048 * 99 < 2**32
cost = F(0)
for r in range(1, 257):
    dual = 9 * r if r < 256 else 8 * 511
    exponent = 3 * 420 * r - 32 * dual
    assert exponent >= 972
    cost += F(4, 2 ** min(exponent, 1024))
assert cost < F(1, 2**969)
for g in range(64):
    bands = [i % 10 for i in range(300) if (414 + i) % 64 == g]
    live = sum(b >= 4 for b in bands)
    assert len(set(bands)) == len(bands)
    assert live >= len(bands) - 2 and live >= 2
for s in range(4):
    for j in list(range(640, 720)) + list(range(1024, 1116)):
        assert not 60 <= 110 * s // 4 + j // 64 <= 64
print(
    "tail pivots",
    len(exponents) + 1024,
    "available lower slots",
    eligible - 11 - eligible // 11,
)
