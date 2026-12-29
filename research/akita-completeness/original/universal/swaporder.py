from fractions import Fraction as F
from math import factorial

assert __debug__


def ext(L):
    return {512 * b + j for b in range(1, 8) for j in L}


def slot(r, s, b):
    start = 3312 + 8 * (10 * s + b) - 512 * r
    return set(range(start, start + 8)) & set(range(512))


def raw(s, b):
    return set(range(8 * (10 * s + b), 8 * (10 * s + b + 1)))


def trial(q, jb, a, b, donor, m9):
    paired = set(range(560, 566)) | set(range(1232, 1238))
    reserved = set(paired)
    avoid = set(paired)
    for s in (24, 25, q):
        avoid.update(raw(s, jb))
        for r in (10, 11):
            avoid.update(ext(slot(r, s, jb)))
    reserved.update(avoid)
    for s in (24, 25, 27):
        cells = ext(slot(10, s, b))
        if s == 27 and cells & avoid:
            return
        reserved.update(cells)
    avoid = reserved.copy()
    z = ext(slot(11, 29, a))
    if z & avoid:
        return
    avoid.update(z)
    reserved.update(z)
    for r, s, m in reversed(((6, 1, 0), (7, 8, 5), (9, donor, m9), (8, 15, 0))):
        z = ext(slot(r, s, m))
        if len(z) != 56 or z & avoid:
            return
        for i in range(23):
            avoid.update(ext(slot(r, i, m)))
            reserved.update(ext(slot(r, i, m)))
    return reserved


for donor in range(19, 23):
    exterior = 5 if donor % 2 == 0 else 6
    reserve = trial(26, 7, 2, 9, donor, exterior)
    assert len(reserve) == (1420 if exterior == 5 else 1532)
    assert min(reserve) >= 512 and max(reserve) < 4096
    bands = range(6, 10) if donor == 19 else range(5)
    positions = set.union(*(slot(9, donor, b) for b in bands))
    assert min(positions) >= 272 and len(positions) >= 32
    assert len(slot(9, donor, exterior)) == 8
    assert all(
        4 * (len(positions) * 64 * s - 255 - 128 - 8 * 128) - 2048 * s >= 516
        for s in (1, 2)
    )
for t in range(28, 61):
    donor = min(22, 16 + (t - 4) // 8)
    cells = [j for j in range(1024) if (1024 * donor + j - 15808) // 128 == t]
    assert len(cells) == (64 if t % 8 == 4 else 128)
    affected = {(1024 * r + j) // 48 for j in cells for r in range(10)} & set(
        range(129, 141)
    )
    assert len(affected) <= (1 if len(cells) == 64 else 4)
    assert all(
        r == 6 for j in cells for r in range(10) if (1024 * r + j) // 48 in affected
    )
q = 2**32 - 99
Q = q**4
assert F(1, 2**376) + 2 * factorial(8) * F(q**17, Q**8) < F(1, 2**375)
assert 8192 * 2**5120 * (F(2 ** (4 * 6144), q**1412) + F(2**6144, q**388)) < F(
    1, 2**1000
)
print("reordered earlier donors checked")
