from fractions import Fraction as F
from itertools import product

assert __debug__


def ext(L):
    return {512 * b + j for b in range(1, 8) for j in L}


def slot(r, s, b):
    start = 3312 + 8 * (10 * s + b) - 512 * r
    return set(range(start, start + 8)) & set(range(512))


def raw(s, b):
    return set(range(8 * (10 * s + b), 8 * (10 * s + b + 1)))


def trial(q, jb, a, b):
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
    for r, s, m in reversed(((6, 1, 0), (7, 8, 5), (8, 15, 0), (9, 22, 5))):
        z = ext(slot(r, s, m))
        if len(z) != 56 or z & avoid:
            return
        for i in range(23):
            avoid.update(ext(slot(r, i, m)))
            reserved.update(ext(slot(r, i, m)))
    return reserved


reserve = trial(26, 7, 2, 9)
assert len(reserve) == 1420
assert min(reserve) >= 512 and max(reserve) < 4096
assert all(len(slot(10, 27, b)) == 8 for b in range(5))
assert 4 * (320 * 64 - 15000 - 30 * 128) - 4096 >= 2400
assert all(4 * (40 * 64 * s - 255 - 128 - 10 * 128) - 2048 * s >= 200 for s in (1, 2))
assert all(88 * 64 * s - 255 - 128 - 2048 * s >= 3000 for s in (1, 2))
for axis, value in product(range(9), range(2)):
    face = (
        next(
            [j for j in range(k, k + 32) if j >> axis & 1 == value]
            for k in range(96, 256, 32)
            if any(j >> axis & 1 == value for j in range(k, k + 32))
        )
        if axis < 4
        else next(
            list(range(k, k + 16)) for k in range(80, 272, 16) if k >> axis & 1 == value
        )
    )
    assert len(face) == 16
    assert min(face) >= 80 and max(face) < 272
    assert all(j >> axis & 1 == value for j in face)
q = 2**32 - 99
Q = q**4
conditional = 2**27 * (F(1, 2**64) + F(4, Q - 2)) + F(1, 2**46)
assert 7 * q**4 * 32**128 * F(1, 2 ** (32 * 27)) < F(1, 2**92)
assert F(101, 100) * (F(18, Q) * conditional + F(144, Q**2) + F(1, 2**180)) < F(
    1, 2**160
)
assert F(2**32, q) ** (300 * 128 + 768) < F(101, 100)
print("four late rows, reserve", len(reserve), "D3 comparison below 2^-160")
assert 6 * 170 <= 4 * 256
assert set(range(11)) == {8 * j % 11 for j in range(170, 181)}
assert 180 + 275 < 1408
assert [min(slot(9, 22, b)) for b in range(6)] == list(range(464, 512, 8))
assert {
    (1024 * r + j - 15808) // 128 for r in (15, 16, 22) for j in range(960, 1024)
} == {4, 12, 60}
assert {(1024 * r + j) // 48 for r in range(12) for j in range(960, 1024)}.isdisjoint(
    range(129, 141)
)
assert 2 * 4096 * 2 ** (512 * 17 + 3000) < q ** (1024 - 636)
print("last donor and structural zero cases checked")
