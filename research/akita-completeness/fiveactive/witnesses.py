from fractions import Fraction as F
from math import comb, gcd

Q = 2**32 - 99
FACTOR = F(251, 250)
ATOM = F(54, 1000)
BASE_LOSS = F(432, 10**12) + F(1, 2**39)
PERIODS = tuple(p for p in range(1, 41) if p // gcd(p, 256) <= 9)


def order(q, m):
    return next(k for k in range(1, m + 1) if pow(q, k, m) == 1)


def support():
    marginal = F((2**87 // comb(64, 31)) * comb(63, 30), 2**87)
    assert marginal >= F(12, 25)
    loss = F(
        64 * sum(comb(1024, i) * 12**i * 13 ** (1024 - i) for i in range(320)),
        25**1024,
    )
    assert loss < F(1, 2**84)
    total = F(1)
    for k in range(1, 10):
        x = F(3141 * k, 19000)
        c = 1 - x * x / 2 + x**4 / 24
        assert 0 < c < 1
        total += 2 * c**320
    assert total / 19 < ATOM
    assert ((1 + F(2, 2**320)) / 3) ** 32 < F(1, 2**50)
    assert FACTOR * (loss + ATOM**32 + F(1, 2**50) + F(1, 2**700)) < F(1, 2**39)
    print(
        "unit inclusion, support loss, coordinate bound",
        *(float(x) for x in (marginal, loss, total / 19)),
    )


def periods():
    assert all(order(p, 128) == 32 for p in (3, 19))
    assert (1**2 + 2) % 3 == (6**2 + 2) % 19 == 0
    assert 1 + 8**2 + 8**4 == 3 * 19 * 73
    assert order(Q, 16) == 4 and pow(Q, 4, 15) == 1
    assert 2 * (2 * 8 * 4**2) ** 2 < Q
    for p in PERIODS:
        span = 6 * p
        step = gcd(span, 256)
        length = span // step
        assert length <= 28 and length % 2 == 1 and gcd(span, 1024) == step
        assert gcd(length, pow(Q, 1024, length) - 1) in (1, 3, 5, 15)
        assert gcd(span, 11) == 1 and span + 11 <= 256
        for start, size in ((0, 32), (32, 28)):
            assert len({(256 * r) % span for r in range(start, start + size)}) == length
        u = p // gcd(p, 256)
        for a in range(u):
            for parity in range(2):
                residues = [
                    {(6 * k + j) % step for k in range(a, p, u)}
                    for j in range(parity, 6, 2)
                ]
                assert residues[0] == residues[1] == residues[2]
                assert len(residues[0]) == p // u
    assert 4**2 * 60**4 < Q
    assert 4 * 60**3 * 4 * 4 * 8 < Q
    assert 2 * 512 * 10 * F((Q + 7) // 8 + 2, Q) ** 256 < F(1, 2**700)
    selected = tuple(x for x in PERIODS if x <= 21)
    assert selected == tuple(range(1, 11)) + (12, 14, 16, 18, 20)
    assert F(4, 10**12) + FACTOR * (F(24, Q**4) + F(600, Q**64)) < F(5, 10**12)
    assert 3704841825849 + 33 + 5000 < 3704842 * 10**6
    print("periods", *PERIODS)
    print("with period-one sign and full image comparison", *selected)


def packing():
    entries = [1 if j in (0, 4) else 2 for j in range(8)]
    assert max(entries) == 2
    assert all(
        entries[j - 1] + entries[(j + 1) % 8] <= (45 if j % 2 else 60) // 15
        for j in range(8)
    )


def reduce_lane(vec, sign, p=19):
    a = 6 if p == 19 else 1
    v = list(vec)
    for j in range(63, 31, -1):
        v[j - 16] -= sign * a * v[j]
        v[j - 32] += v[j]
    return tuple(x % p for x in v[:32])


def dimension(columns, p=19):
    basis = {}
    for col in columns:
        v = list(col)
        for k, w in sorted(basis.items()):
            v = [(x - v[k] * y) % p for x, y in zip(v, w, strict=True)]
        if not any(v):
            continue
        j = next(i for i, x in enumerate(v) if x)
        basis[j] = tuple(x * pow(v[j], -1, p) % p for x in v)
    return len(basis)


def rank_test(pattern):
    p = len(pattern)
    assert p in PERIODS
    assert all(len(row) == 2048 for row in pattern)
    u = p // gcd(p, 256)
    lanes = []
    for a in range(u):
        for h in range(16):
            if any(any(pattern[k][h + 16 :: 32]) for k in range(a, p, u)):
                continue
            lanes.append(
                tuple(
                    sum(pattern[k][h + 32 * t] for k in range(a, p, u))
                    for t in range(64)
                )
            )
    return min(dimension(reduce_lane(v, s) for v in lanes) for s in (-1, 1))


def examples():
    for p in PERIODS:
        for rank in (0, 1, 5, 6, 11, 12, 16):
            pattern = [[0] * 2048 for _ in range(p)]
            for i in range(rank):
                pattern[0][33 * i] = 1
            assert rank_test(pattern) == rank
            if rank:
                pattern[0][16] = 1
                assert rank_test(pattern) == rank - 1
    print("rank controls", len(PERIODS) * 13)


if __name__ == "__main__":
    support()
    periods()
    packing()
    examples()
