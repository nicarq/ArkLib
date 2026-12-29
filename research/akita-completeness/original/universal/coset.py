from fractions import Fraction as F

from carryrange import lengths

assert __debug__


def threshold(d, m):
    k = 44 * (4096 - d) - 21504 - 10 * m
    return (311 * k - 13 * min(k, 46080)) / F(4400) - 96 * m


for d, target in ((1536, 2756), (1968, 4776)):
    limit = max(m for m in range(100) if threshold(d, m) >= target)
    print(d, limit, threshold(d, limit), threshold(d, limit + 1))


def bound(j):
    n = (
        min(a for upper in (False, True) for a, c in lengths(j, upper) if c)
        if j < 11
        else 2**32 - 99
    )
    atom = F(2 * n * n + 1, 3 * n**3)
    joint = F(2 * (n + 1), 3 * n**3)
    if j == 11:
        atom = F(1, n)
        joint = atom**2
    penalty = 96 + F(3 * 311 * (j - 1), 4400)
    b = F(803, 10) - penalty
    assert (atom * joint) ** b.denominator <= F(2) ** b.numerator
    return n, atom, joint


for j in range(2, 12):
    print(j, bound(j)[0])
for d, target in ((1536, 2756), (1968, 4776)):
    m = int((threshold(d, 0) - target) // F(803, 10))
    print(d, m, threshold(d, 0) - F(803, 10) * m)
