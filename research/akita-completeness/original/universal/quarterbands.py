from fractions import Fraction as Q

from halfbands import ROWS, exponent, striped
from vectorprice import costs, eta

assert __debug__


def check():
    for r in ROWS:
        assert striped(r) == striped(r, 2)
    support = {
        128 * k + 64 * s + h for k in range(16) for s in range(2) for h in range(16)
    }
    fold = {x % 1024 for x in support}
    assert all(sum(i % 4 == r for i in fold) == 64 for r in range(4))
    for j in range(4):
        a = 32 if j % 2 == 0 else 0
        raw = {4 * l + a // 16 + 64 * s for l in range(16) for s in range(2)}
        assert {i % 4 for i in raw} == {a // 16}
        idx = {a + l + 64 * s for l in range(16) for s in range(2)}
        offsets = {(32 * j - i) % 128 - 17 for i in idx}
        assert offsets == {n for n in support if n < 128}
        for i in idx:
            w = (32 * j - i) % 128
            assert all((32 * j + t - i) % 128 == w + t for t in range(32))
        assert sum(int(i % 4 == 0) for i in range(32 * j, 32 * j + 32)) == 8
    assert 2 * 64 * 24 == 2 * 1536
    assert 9 * 128 * 44 <= 50714
    assert exponent(1536, 50714) >= 2756 > exponent(1536, 50715)
    assert 4 * (512 + 177) == 2756
    v = 2**136 * (
        160 * (Q(1, 2**170) + 256 * eta**64 * Q(1, 2**166))
        + 320 * (1 + 256 * eta**32) * Q(1, 2**178)
    )
    e, _ = costs()
    assert e + v < Q(5, 1000)
    print("extra", float(v), "combined", float(e + v))


if __name__ == "__main__":
    check()
