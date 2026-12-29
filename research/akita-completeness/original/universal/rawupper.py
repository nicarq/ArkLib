from fractions import Fraction as F

q = 2**32 - 99
D = 2048
assert __debug__
assert q**D > 2**65535
assert q ** (D // 2) > 2**32767
assert (F(8, 5)) ** 2048 >= 2**1388
for k in range(352, 384):
    assert (6144 + k) // 48 == 135
    assert (15 * 1024 + k - 12288) // 32 == 107
    assert (k - 352) // 16 in (0, 1)
assert 8 * 135 - 8 * 128 - 11 == 45
assert {j // 11 for j in range(45, 53)} == {4}
lo = 100000
hi = 100000
for b in [0, 1]:
    sl = set(range([0, 27][b], [27, 55][b]))
    for ext in [0, 1]:
        n = len(
            [i for i in range(7, 65, 8) if i not in sl and (i < 33 or i >= 60 or ext)]
        )
        for s in range(57):
            if b == 1 and not ext and s > 12:
                continue
            if s <= 11 or (not ext and b == 1 and s == 12):
                e = s - 2 if s == 12 else s
                g = 256 + (1 - ext) * D + 128 * n + 1024 * e
                bits = min(65535 - 20480 - 3 * g, 65535 - 16384 - 3 * (g + D) + 1388)
                lo = min(lo, bits)
            else:
                d = 1024 * s + (n + 5 + 2) * D
                for r in range(1, 256):
                    loss = min(
                        (d + 510) * r // 128 if r <= 128 else d + 510,
                        d * r // 256 + 510,
                    )
                    bits = (
                        (s - 2 + 2 * ext) * 4 * r * 32
                        - 1
                        - 4 * (loss + 16 * r)
                        - 32 * (r - 1)
                    )
                    hi = min(hi, bits)
                    assert bits >= 205 * r, (b, ext, s, r, bits)
print(lo, hi)
