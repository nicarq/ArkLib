"""Pay simultaneously for the response and image of each possible monomial row."""
from fractions import Fraction as F
from math import ceil, comb
from prefix import DIGIT, SUFFIX, two_level
from bounds import Q, setup_transfer, unit_certificate

SCALE = 2**96
TARGET = 24_300_000


def up(x):
    return F(ceil(x*SCALE), SCALE)


def base(step, threshold):
    r = F(10000+step, 10000)

    def moment(w):
        return up(sum(r**(w*x*x) for x in range(-16, 16))/32)

    m = (F(2**32, Q)**4 * moment(1)**6 * moment(2)**18)
    t, rest = divmod(threshold-7168, 256)
    assert t > 0
    return r, up(m/r**t)**256 * up(1/r**rest)


def bits(q):
    b = q.denominator.bit_length() - q.numerator.bit_length()
    if q * 2**b >= 1:
        b -= 1
    assert q * 2**b < 1 <= q * 2**(b+1)
    return b


def unrestricted_shifts(width, occupied, threshold):
    r, cost = base(46, threshold)
    letter = up(256 * r**744)
    weight = sum(comb(width, k)*letter**k for k in range(1, occupied+1))
    return bits(cost*weight)


def adaptive_shifts(width, exceptions, threshold):
    r, cost = base(31, threshold)
    assert width in (272, 512)
    letters = up(1+2*r**744)**272 * up(1+2*r**682)**(width-272)
    choices = sum(comb(width, k)*127**k for k in range(exceptions+1))
    return bits(cost*letters*choices)


def report():
    assert setup_transfer()['ideal_iid_bits'] == 175
    assert unit_certificate()['prime'] == Q
    assert 12*31*2 == 744 and 11*31*2 == 682
    assert 11*512+272 == 5904
    assert 12*1676400+12*DIGIT+SUFFIX <= TARGET
    assert 11*1695000+1472000+12*DIGIT+SUFFIX <= TARGET
    for width, slots, u in [(512, 179, 1695000), (272, 198, 1472000)]:
        a = unrestricted_shifts(width, slots, 1676400)
        b = adaptive_shifts(width, 11, u)
        print(width, slots, a, b)
        assert min(a, b) >= 206
    assert 24 * 2**201 < 2**206
    assert 2**170*(2**2 + 1) < 2**175
    assert two_level(TARGET, F(0)) >= 173
    print("combined uniform 201, ideal 175, attempts 173, joint 170")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    report()
