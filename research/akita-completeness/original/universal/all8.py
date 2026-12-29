from fractions import Fraction as F

from suffixrows import D, eta, q

assert __debug__
assert 2 * (2 * 4 * 4 * 256) ** 2 < q
assert q**2600 * 100 > 99 * 2 ** (32 * 2600)
assert 152 * D + 1536 + 29 * 2048 + 512 == 182 * D
assert 3 * 182 - 8 * 64 >= 32 and 3 * 191 - 8 * 64 < 64
assert 190 * D + 256 + 30 * 128 == 192 * D
assert 2 * 32 * 256 == 128 * 128


def check():
    margin = []
    for f in range(256, 2049, 128):
        if f == 384:
            continue
        for g in (0, 128, 256):
            d = f + g
            for m in range(128, d + 1, 128):
                if f == 256 and g == 0:
                    if m == 128:
                        continue
                    t = 200
                elif f == 256:
                    t = 128
                else:
                    p = d - m
                    r = (p + 190) // 64 + 1
                    assert 1 <= r <= 128
                    assert 64 * r - p >= 191
                    t = 257 - 2 * r
                entropy = 2 * f + max(0, f - 512) + 32 * g + 30 * t
                margin.append((entropy - 4096 - 4 * m, f, g, m, t))
    assert min(margin)[0] >= 800
    n = F(1, 2**190)
    moments = 4 * 128 * n
    gcd = 2 * (F(1, 2**256) + F(2**127, 2 ** (62 * 56)))
    v = 2 * (2 * F(q**64, 2 ** (4096 - 512)) + F(q**128, 2 ** (8192 - 512)))
    p = eta * (F(1, q**2048) + moments + gcd + v + F(2, 2**512) + F(60, 2**800))
    assert p < F(1, 2**180)
    print(min(margin), "R8 full ten-band projection <2^-180")


if __name__ == "__main__":
    check()
