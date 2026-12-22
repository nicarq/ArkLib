from fractions import Fraction as Q
from functools import cache
from math import ceil

from levels import DECREASE, occupancy
from universal import tailcap

assert __debug__


@cache
def rows(A, b, single):
    end = 128 * (b + 1) if single else 1024
    possible = set(range(60))
    for i in range(128 * b, end):
        possible.update((16768 + 11 * i + j) // 256 for j in range(11))
        possible.update((15360 + (11 * i + j) // 8) // 256 for j in range(11))
    return frozenset(r for r in possible if r < 109 and r % 8 in A)


@cache
def tighter(A, b, single, p):
    valid = rows(A, b, single)
    d = len({r % 4 for r in A})
    free = d <= 2 and (3 not in A or 4 not in A)
    cap = mean = t = 0
    for j in range(p, 30720, 512):
        if j < 12288:
            lane = j // 16 % 3
            cap += 224 * (0, 4, 6, 7, 8)[d] ** 2 if lane == 2 else 14336
            mean += (7168, 4840, ceil(Q(224 * 31 * 16 * (len(valid) + 1), 14400)))[lane]
        elif j < 29888:
            r = (j - 12288) // 32 if j < 15808 else (j - 15808) // 128
            if r == 109 or r in valid:
                cap += 8200 if 15808 <= j < 29696 else 14336
                mean += 14336 if j >= 29696 and not free else 4817
                t += int(j >= 15808 and (j < 29696 or free))
        else:
            z = tailcap(j - 29696)[0]
            cap += z
            mean += z
    h, U = occupancy(A, p)
    assert cap <= h and mean <= U and 0 <= mean - DECREASE * t
    return cap, mean, t


def check():
    assert 6 * 2560 == 15360 == 60 * 256
    assert 4816 + Q(85, 2) * 224 * Q(7189, 10**9) < 4817
    for b in range(8):
        for one in (False, True):
            allowed = range(128 * b, 128 * (b + 1) if one else 1024)
            A = tuple(range(8))
            z = set()
            for i in allowed:
                tir = 16768 + 11 * i
                for c in [tir, tir + 10]:
                    z.add(c // 256)
                for c in [15360 * 8 + 11 * i, 15360 * 8 + 11 * i + 10]:
                    z.add(c // 2048)
            assert rows(A, b, one) == (z | set(range(60))) - {109}
    print("S1 physical rows", 16)
    print("rows for residues 1,5 and slice zero", sorted(rows((1, 5), 0, True)))


@cache
def slots(A, b, sole):
    assert sole < 0 or sole // 128 == b
    z = set()
    t = set()
    for i in [sole] if sole >= 0 else range(b * 128, b * 128 + 128):
        for j in range(11):
            q = 16768 + 11 * i + j
            if q // 256 in rows(A, b, True) or q // 256 == 109:
                z.add(q)
                if sole >= 0:
                    t.add(q % 256)
            q = 15360 + (11 * i + j) // 8
            if q // 256 in rows(A, b, True):
                z.add(q)
    z.update(range(109 * 256 + 128, 109 * 256 + 195))
    for r in rows(A, b, True):
        if r < 60:
            z.update(range(256 * r, 256 * r + 256))
    values = [[0, 0, 0] for _ in range(256)]
    for q in z:
        u = 16
        if sole >= 0 and q < 15360:
            if q % 6 == 5:
                continue
            if q % 6 == 4:
                u = 1
        c = q % 256
        values[c][0] += u
        values[c][1] += 1
        values[c][2] = int(c in t)
    return values


@cache
def exact_one(A, b, sole, p):
    cap, U, t = tighter(A, b, True, p)
    values = slots(A, b, sole)
    high = ceil(Q(224 * 31 * 16 * (len(rows(A, b, True)) + 1), 14400))
    for i in range(p, 12288, 512):
        c = i // 48
        plane = i // 16 % 3
        v, n, touched = values[c]
        assert v <= 16 * n and n <= len(rows(A, b, True)) + 1
        raw = 224 * 31 * v
        m = (
            4817 if touched else 7168,
            min(4840, ceil(Q(raw + 224 * 53, 256))),
            min(high, ceil(Q(raw, 14400))),
        )[plane]
        U -= (7168, 4840, high)[plane] - (m if n else 0)
        if not n:
            cap -= (
                224 * (0, 4, 6, 7, 8)[len({r % 4 for r in A})] ** 2
                if plane == 2
                else 14336
            )
    assert 0 <= U - t * DECREASE <= U <= cap
    return cap, U, t


if __name__ == "__main__":
    check()
