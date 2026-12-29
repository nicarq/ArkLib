from fractions import Fraction

assert __debug__
q = 2**32 - 99
assert q**1024 > 2**32767
assert 2 * 15**2 < q


def visible():
    worst = 10**8
    for n in range(1, 7):
        for x in range(9 * n + 1):
            for y in range(9 * n + 1):
                total = x + y
                if total < n:
                    continue
                h = max(n, (total + 1) // 2, x, y)
                loss = 4 + total + max(0, min(9, x) - 1) + max(0, min(9, y) - 1)
                assert loss <= 4 * h + 2
                cost = 4096 * loss + n * (4096 + 8 * 256)
                worst = min(worst, 32767 * h - cost)
    assert worst >= 2047
    assert 32767 - 4096 * 5 - 8 * 256 >= 2047
    assert q**768 > 2 ** (2047 + 4096 + 8 * 256)
    print("rank test slack", worst)


def loss():
    def bit(n):
        return Fraction(1, 2**n)

    pairs = 1 + 65 + 65 * 64 // 2
    scans = 6 * pairs * 2**7 * 2
    prior = scans * (55 * 512 * 9 * bit(187) + 255 * bit(4094))
    prior += 6 * 9 * 256 * bit(4094)
    axis = 18 * 2 * bit(500)
    rank = 2 * bit(2047) + bit(320)
    early = 6 * bit(32767 - 4096 - 8 * 256)
    expanded = 6 * pairs * 9**6 * (3**6 * (axis + rank) + early)
    assert expanded < bit(277)
    assert prior + expanded < bit(147)
    print("scans", scans, "lists", 6 * pairs * 9**6, "loss < 2^-147")


visible()
loss()
