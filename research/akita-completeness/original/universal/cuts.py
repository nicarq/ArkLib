from fractions import Fraction as F

from beforef import J, checks

assert __debug__


def domain(D, lo, hi):
    return {j for j in D if lo <= j // 16 < hi}


def directions(C):
    return sum(j % 16 < 8 and j + 8 in C for j in C)


def test():
    m = []
    for D in checks(J):
        high = domain(D, 141, 254) - set(range(218 * 16, 220 * 16))
        low = domain(D, 32, 126)
        full = low | high | domain(D, 126, 129)
        chunks = sum(j % 2 == 0 and j + 1 in high for j in domain(D, 141, 218))
        assert chunks >= 322
        assert directions(high) >= 415 and directions(low) >= 117
        assert directions(full) >= 645
        assert 4 * (128 * 415 - 25 * 1024 - 1022) - 32768 >= 2000
        assert 4 * (128 * 117) - 32768 >= 2000
        fresh = {j for j in low if (j ^ 8) in low}
        tops = sum(((109 * 256 - 16768) * 8 + j // 2) % 11 == 10 for j in fresh)
        assert ((8 * len(fresh) - 2 * tops) * 128) // 3 - 65536 >= 12000
        assert 4 * (128 * (directions(full) - 16) - 69 * 1024 - 1022) - 32768 >= 2000
        m.append(chunks)
    print("intact D1 chunks", min(m))
    p = lambda n: F(1, 2 ** min(1000, n))
    price = F()
    for r in range(1, 257):
        R = 122 * r - (511 * r // 256 if r < 128 else 511)
        assert 4 * R - 64 * r >= 410
        price += 4 * p(4 * R - 64 * r)
    assert 2 * p(178) + 4 * 924 * price + 2**24 * p(1000) < p(176)
    print("joint exception < 2^-176")


if __name__ == "__main__":
    test()
