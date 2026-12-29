q = 2**32 - 99
assert __debug__
assert q**1024 > 2**32767
lo = hi = 10**8
for k in range(432, 688, 16):
    rows = [
        (r * 1024 + k - 15808) // 128
        for r in range(30)
        if 15808 <= r * 1024 + k < 29888
    ]
    m = sum(i >= 65 for i in rows)
    assert len(rows) <= 14 and m in [5, 6] and 109 not in rows
    for b in [0, 1]:
        sl = set(range(110 * b // 4, 110 * (b + 1) // 4))
        for parity in [0, 1]:
            assert (
                len([a for a in range(k, k + 16) if (a - 432) % 8 == 2 * b + parity])
                == 2
            )
        for exterior in [False, True]:
            f = sum(
                t < 65 and t not in sl and (exterior or t < 33 or t >= 60) for t in rows
            )
            g = 2047 + (0 if exterior else 2048) + 5 * 1024 + 128 * f
            for r in [6, 10, 11]:
                z = m + r - 11
                if z <= 0:
                    continue
                lo = min(lo, 65535 - 3 * (2048 * (11 - r) + g) - 32 * 128 * z)
        for s in range(6, 57):
            d = 1024 * s + 6143 + 636 + len(rows) * 128
            for signs in [1, 2]:
                price = (s - 2) * 32767 - 8192 - 4096 * signs - 8 * d // signs
                hi = min(hi, price)
print(lo, hi)
assert min(lo, hi) >= 1000
