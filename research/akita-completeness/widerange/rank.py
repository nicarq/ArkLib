from fractions import Fraction as F
from itertools import combinations

q = 2**32 - 99
K = set(range(153, 184))


def taps(r):
    if r >= 55:
        return set()
    base = 8 * (r if r < 27 else r - 27)
    return set(range(base, base + 8))


def row_cost():
    sizes = []
    for r, s in combinations(range(60), 2):
        blocked = taps(r) | taps(s)
        allowed = {k for k in K if k not in blocked and k - 88 not in blocked}
        sizes.append(len(allowed))
    assert min(sizes) >= 15
    print("minimum clean directions before four constraints", min(sizes))
    for w in (42, 43, 44):
        n = max((6 * (i + w) - 1) // 256 - (6 * i) // 256 + 1 for i in range(2561 - w))
        print("width, maximum rows", w, n)
    assert all(
        (j + 704) < 1408 and 704 % (11 * r) == 0
        for j in range(256)
        for r in (1, 2, 4, 8)
    )
    assert len(K) == 31 and all(53 <= k - 88 < 128 for k in K)
    plane = [(j // 256) % 4 for j in range(4 * 2048, 12 * 2048)]
    assert sum(x >= 2 for x in plane) == 8192


def geometry():
    for a in range(4):
        C = set(range(32, 256)) - set(range(216, 224)) - set(range(64 * a, 64 * a + 53))
        H = set(range(64 * a + 4, 64 * a + 12))
        assert {x % 88 for x in H} <= {x % 88 for x in C}
        crossing = {c + 88 for c in C if c < 128 <= c + 88 and c + 88 in C}
        assert {(c - 128) % 11 for c in crossing} == set(range(11))
        if not a:
            assert K | {k - 88 for k in K} <= C
        print(
            "output, crossing pairs, independent slots",
            a,
            len(crossing),
            len({(c - 128) % 11 for c in crossing}),
        )
    assert all(any(t % 11 <= 3 for t in range(8 * s, 8 * (s + 1))) for s in range(11))


def fees():
    M = max(2 * 8**e * ((q + 8 ** (e + 1) - 1) // 8 ** (e + 1) + 2) for e in range(4))
    perturb = 8 * F(M, q) ** 256
    assert perturb < F(1, 2**500)
    bit = F(2**31, q) ** 256
    bad_bit = 4 * 27 * bit
    assert bad_bit < F(1, 2**249)
    Q = 2047
    d = 27
    ell = Q // d
    pos = 3 * 2048 + Q + 6650
    zero = 3 * 2048 + Q + 5112
    charge = 2 * F(q**64 * 16**pos, q ** (2048 - ell))
    other = 2 * F(q**64 * 16**zero * 2**8192, q**2048)
    assert charge < F(1, 2**1200) and other < F(1, 2**2000)
    for t in range(Q + 1):
        u = t // 11
        assert 16 ** (t - u) >= q**u
    print("positive D, ell, zero D, bits", pos, ell, zero, 8192)
    print(
        "floor bit savings",
        *(
            x.denominator.bit_length() - x.numerator.bit_length() - 1
            for x in (perturb, bad_bit, charge, other)
        ),
    )
    total = F(251, 250) * (F(1, 2**20000) + perturb + bad_bit + 3 * charge + other)
    assert total < F(1, 2**248)
    print("selected mass of outputs 0 through 3 below 2^-248")


if __name__ == "__main__":
    row_cost()
    geometry()
    fees()
