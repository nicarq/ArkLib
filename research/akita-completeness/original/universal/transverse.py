from fractions import Fraction as F

assert __debug__
q = 2**32 - 99
D = 2048
assert 45 * D <= 1024 * D and 2 * 1024 * D * 99 < 2**32
assert pow(q, 1024, 4096) == 1
assert 2 * 15**2 < q and 2 * 7**2 < q
for t in range(66, 109):
    for j in range(32, 254):
        lo = 8 * (256 * t + j - 16768)
        assert 8 * (256 * t - 16768) <= 11 * (lo // 11)
        assert 11 * ((lo + 7) // 11 + 1) <= 8 * (256 * (t + 1) - 16768)
        assert 0 <= lo and lo + 8 <= 8 * 11 * 1024

base = 2 * D + 511 + 511 + 2047 + 116 * 128
assert base == 22013
assert 222 - max(22 + 5, 42) - 65 - 64 == 51
assert 222 - max(22 + 5, 42) - 38 - 116 == 26
assert 51 * 1024 * 2 - 32 * (1024 + 512 + 511) > 38000
assert 26 * 1024 * 2 - 32 * (1024 + 512) == 4096
for mode, p in ((1, 37), (0, 38)):
    d = base + (4 - mode) * 511
    assert d == (23546 if mode else 24057)
    for s in (1, 2):
        cost = 32 * (384 + 64 * s + 511 * mode)
        surplus = (8 // s) * ((64 - p) * 1024 * s - d) - cost
        assert surplus >= 2000
        print("formal dual", mode, "rank", p, "small signs", s, "surplus", surplus)
    direct = d + (32 * (512 + 511 * mode) + 512) // 4
    assert 4 * (direct - d) - 32 * (512 + 511 * mode) >= 512
    print("direct threshold", direct)

for r in range(24, 29):
    row = [64 * r + j - 988 for j in range(64)]
    assert all(65 <= i // 8 < 110 for i in row)
    a = 55 if r in (24, 25) else 82
    affected = []
    for i in row:
        address = i - 8 * (55 if i < 656 else 82)
        if address >= 32:
            assert address == i - 8 * a
            affected.append(address)
    if r == 26:
        assert set(affected) == set(range(32, 84))
    for b in (2, 3):
        delta = 64 * r - 988 - 8 * a - 64 * b
        assert delta != 0
        edges = [
            (j, j + delta)
            for j in range(64)
            if j + delta in range(64) and 64 * b + j + delta in affected
        ]
        assert all(64 * b + k in affected for j, k in edges)
        assert all((j < k) == (delta > 0) for j, k in edges)
        print(r, b, delta, len(edges))
assert 32 * 16 >= 480
assert 16 * 64 == 1024
assert 4 * 128 == 512
assert 12 * 43 * 2 * 2 * F(1, 2**4096) + 12 * 4 * 2 * F(1, 2**512) < F(1, 2**500)
assert F(1, 2**175) + F(1, 2**182) + F(1, 2**737) + F(1, 2**500) < F(1, 2**174)
print("projection and filtration checked")
