from fractions import Fraction

assert __debug__
q = 2**32 - 99
assert q % 4 == 1 and pow(q, 1024, 4096) == 1 and pow(q, 512, 4096) != 1
assert pow(q, 64, 256) == 1 and pow(q, 32, 256) != 1
assert 2 * 60**2 < q and q > 2**31
c = Fraction(sum((16 - abs(j)) ** 2 for j in range(-15, 16)), 16**4)
fourth = q * Fraction(2**32, q) ** 4 * c**8
assert fourth**1000 * 2**4657 < 1


def layout(row):
    first = 4 + 8 * (row - 16)
    for j in range(16):
        start = 1024 * row + 64 * j
        assert divmod(start - 15808, 128) == (first + (j + 1) // 2, 64 * ((j + 1) % 2))
        assert 15808 <= start <= 29888 - 64
        assert (start - 15808) % 16 == 0


def levels(maximum=16):
    profiles = {(0, 0, 0, 0)}
    for _ in range(maximum):
        following = set()
        for n, d, effective, loops in profiles:
            for k in range(1, maximum + 1 - n):
                for a in range(1 + k // 2):
                    gain = min(k, 2 * k - 4 * a)
                    following.add(
                        (n + k, d + a, effective + gain, loops + (k if a == 0 else 0))
                    )
        profiles = following
        yield from profiles


def price(bands, effective):
    return Fraction(4657 * 1024 * effective, 4000) - 2048 * bands - 8


for row in range(16, 29):
    layout(row)
for n, d, effective, loops in levels():
    surplus = n - 2 * d
    assert effective >= surplus
    if not loops and surplus:
        assert effective >= surplus + 1
    if surplus:
        assert effective >= 2 or loops
    if not effective:
        assert not surplus
for bands, spare in enumerate((2, 4, 6, 8, 9, 11, 13, 14, 16), start=1):
    assert price(bands, spare) > 200
    assert price(bands, spare - 1) <= 200
    print(bands, spare, int(price(bands, spare)))
assert price(1, 2) > 328
assert 31 * (1024 - 128 * 7) // 2 - 4 >= 1900
assert Fraction(1, 2**328) + Fraction(1, 2**1900) < Fraction(1, 2**327)
