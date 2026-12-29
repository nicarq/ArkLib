from fractions import Fraction as F

assert __debug__
q = 2**32 - 99
Q = q**4
assert pow(q, 64, 256) == 1 and pow(q, 32, 256) != 1
assert next(i for i in range(1, 9) if pow(q, i, 16) in (1, 15)) == 4
assert 256 * 16 == 4096
assert 32 * 512 * 8 == 1024 * 128
assert 32 * 64 // 4 == 512
assert 2 * 256 - 1 - 64 == 447 and 512 - 447 == 65
for b in (4, 5):
    assert 256 <= b * 64 < (b + 1) * 64 <= 640
    for s in range(32):
        for t in range(4):
            for p in range(8):
                j = 32 * s + 16 * (t // 2) + 2 * p + t % 2
                assert j in range(1024)
                for i in (0, 127):
                    k = 128 * j + i
                    assert k // (8 * 256) * 256 + k % 256 == s * 512 + t * 128 + i
                    assert k // 256 % 8 == p
                assert (b * 1024 + j) // 2 < 11264
assert 64 * 2 == 128
d = 16 * 12
assert d < Q
bad = F(2 * d**3, Q**2)
assert 4 * bad + F(1, 2**737) < F(1, 2**230)
assert 4 * d < Q
assert 4 * F(d, Q) + F(1, 2**737) < F(1, 2**118)
assert 4 * 2 * 12 * F(1, Q**2) + 4 * bad + F(1, 2**737) < F(1, 2**230)
print("two high bands, four sign tests, degree and prices checked")
