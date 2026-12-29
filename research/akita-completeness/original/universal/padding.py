from fractions import Fraction as F

from grouped import raw, tile
from m5 import p
from tiles import TABLE as unc

assert __debug__
CAP = 6200
DELTA = F(1, 20000)


def digits():
    cdf = p.square_cdf(1)
    den = cdf[CAP]
    bins = [
        cdf[min(CAP, i + 49)] - (cdf[i - 1] if i else 0) for i in range(0, CAP + 1, 50)
    ]
    assert sum(bins) == den and den * 10000 > 9996 * (1 << 512)
    for n in range(1, 5):
        assert p.quantile(n) + CAP <= p.quantile(n + 1)
    top = p.quantile(3) + 7 * 14336 + 224
    assert top == 125671
    largest = max(
        unc[i] * den
        - sum(a * b for a, b in zip(bins, p.TABLE[i : i + len(bins)], strict=True))
        for i in range(p.up(top, 50) + 1)
    )
    assert largest <= DELTA * p.UNIT * den
    print("worst spectral shift loss", float(F(largest, den * p.UNIT)))
    return F(1 << 512, den)


def geometry():
    possible = {12, 13, *raw}
    for t in range(64):
        hits = [r for r in range(30) for b in range(10) if tile(r, b) == t]
        assert len(hits) == (4 if 10 <= t < 30 else 5)
        assert sum(r in possible for r in hits) <= 2
    return 10 * 8 * len(possible)


def check():
    count = geometry()
    assert count == 720
    density = digits()
    assert density**count * F(p.exp2up(F(9, 2) * 512 * DELTA), p.ONE) < F(105, 100) ** 8

    def b(n):
        return F(1, 2**n)

    s = F(101, 100)
    total = (
        b(171)
        + b(182)
        + s**8
        * (
            64 * b(151)
            + b(148)
            + b(160)
            + 592 * b(160)
            + 512 * b(162)
            + b(152)
            + F(105, 100) ** 2 * (b(149) + b(157) + 3 * 512 * 15 * b(155))
        )
        + F(39, 40) ** 4096
    )
    assert total < b(139)
    print("joint price in 2^-139 units", float(total * 2**139))


if __name__ == "__main__":
    check()
