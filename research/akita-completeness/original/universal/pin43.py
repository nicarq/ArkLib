from math import comb

assert __debug__
a = 6651
c = 2044 + 25 * 128
d = 50000
assert 5 == len({i // 32 for i in range(88, 216)}) and 20 == sum(
    i % 10 in [1, 2, 3] for i in range(162, 226)
)


def rank(t, p):
    if t < 128:
        return p * t - (16 * a + d) * t // 2048
    return p * t - d // (16 // ((t + 127) // 128) if t < 1024 else 1) - a


def margin(t, p, m=0):
    R = rank(t, p) - m
    h = max(2 * R, (8 * R - 44 * t) // 3) - 32 * (2 * t - 1)
    if 64 <= t < 128:
        z = p * t - (a - 2176) * t // 128 - d // 16 - 2176 - m
        h = min(h, 2 * z - 32 * (2 * t - 65))
    return h


h1 = margin(1, 157)
assert h1 >= 165
for r in range(257):
    R = (
        488 * r - (d + 2 * c) * r // 256
        if r < 64
        else (976 * r - (2 * c - 3200) * r // 128 - d - 3200) // 2
        if r < 128
        else 488 * r - d - c
    )
    m = min(R, 4095 + 32 * r + 64)
    b = comb(1024 * r, m).bit_length() + 32 * (r + 1) if r else 0
    assert (113 * 1024 - d - a - m) * 2955 // 1000 - 32 * 1024 - b >= 240
    assert (113 * 2048 - d - a - m) * 2 - 32 * 2048 - b >= 240
    if m >= 4095 + 32 * r + 64:
        continue
    tmax = (m - 32 * r - 64) // 2 if r else 1
    for t in range(max(2, tmax), 2049):
        z = margin(t, 115, m) - b
        if z >= 240:
            continue
        h = margin(t, 157, m) - b
        x = 2 * (113 * (1024 - t) - d - a - m) - 32 * (1024 + 2 * t) - b
        assert t <= 511 and min(x, h) >= 240, (r, t, x, h)
print("common rank 43", d, h1)
