from fractions import Fraction as F

from seedprice import above, sigma

assert __debug__


def prices():
    centered = 1024 * (224 * 192 - 9632) * sigma
    assert above(centered / 16) ** 16 < 2**292
    assert 368 - 14 == 354 and 10264 - 14 == 10250
    assert min(9270, 9050) - 970 - 48 * 164 == 208
    extra = 8 * (F(1, 2**208) + F(1, 2 ** (354 - 292)) + F(1, 2 ** (2500 - 970)))
    enlargement = (1 + F(1, 2**30)) ** 48 * (1 + F(1, 2**39)) + extra
    assert enlargement < 1 + F(1, 10**7)
    assert 3 * F(1, 10**7) < F(1, 10**6)
    print("relative envelope", float(enlargement))


if __name__ == "__main__":
    prices()
