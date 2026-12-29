from fractions import Fraction as F
from math import ceil, log2

from guardhash import charge, q, slot, tile
from guards import classes, density, six, walk

assert __debug__

patterns = (
    ((0, 2), (1, 5)),
    ((0, 6), (2, 1)),
    ((2, 2), (3, 5)),
    ((0, 1), (2, 6)),
)


def footprint(t, c):
    return {(48 * tile(t, c) + a) % 512 for a in range(48)}


def geometry():
    remaining = set(range(512))
    for pattern in patterns:
        pairs = [(t, c) for r, c in pattern for t in range(66, 82) if t % 4 == r]
        slots = {slot(t, c) for t, c in pairs}
        assert len(slots) == 8 and all(slot(t, c) == slot(t + 27, c) for t, c in pairs)
        mask = set().union(*(footprint(t, c) | footprint(t + 27, c) for t, c in pairs))
        assert len(mask) == 128 and mask <= remaining
        remaining -= mask
        guards = {}
        for t in range(65, 110):
            for c in range(1, 7):
                if slot(t, c) not in slots and footprint(t, c) <= mask:
                    guards[t] = c
                    break
        assert len(guards) >= 26
        slots.update(slot(t, c) for t, c in list(guards.items())[:26])
        assert len(slots) <= 34
        lo = sum(i < 128 for i in slots)
        assert lo <= 19 and len(slots) - lo <= 25
        print(pattern, lo, len(slots) - lo)
    assert not remaining
    assert min(112 - 19 - 66, 123 - 25 - 65) == 27
    assert (
        min(
            2 * (27 * (r - 84 * (r == 2048)) - charge - 25 * 84) - 32 * (r + 168)
            for r in (1024, 2048)
        )
        >= 2216
    )


def losses():
    p = density * (F(1, 254) + F(1, 2**15))
    weak = {3: classes(3), 8: six(8), 9: six(9), 15: walk(15)}
    guard = 126 * p**25 + sum(2 * h * x**26 for h, x in weak.items())
    err = (
        (q + 1) * (q - 1) ** 2 * F(1, q**8)
        + 2 * (q + 1) * (q - 1) * F(1, q**8)
        + 16 * F(1, q**12)
        + 16 * F(1, q**8 - q**4)
    )
    print(-log2(guard), -log2(err))
    assert guard < F(1, 2**169)
    assert F("1.01") * (guard + err * 25 + F(1, 2**1200)) < F(1, 2**155)


A = sorted((3 * k) % 512 for k in range(224, 352) if k % 16 in (0, 15))
Y = sorted(
    (3 * (16 * tile(s, c) + 2 * i + c % 2)) % 512
    for c in (0, 7)
    for s in range(4)
    for i in range(8)
)
reserve = sorted(set(range(401, 479)) & set(Y) - set(A))
changed = sorted({j for i in A for j in [i, i + 1]})


def endpoints():
    assert set(A) & set(Y) == {445, 448}
    assert all((i + j) % 512 not in A for i in A for j in [1, 2])
    assert set(changed).isdisjoint(i + 1 for i in reserve)
    assert all(i in reserve for i in [415, 421, 427, 466, 472, 478])
    assert {t for t in range(65, 110) if tile(t, 0) % 32 == 20} == set(
        range(67, 110, 4)
    )
    assert {t for t in range(65, 110) if tile(t, 7) % 32 == 19} == set(
        range(66, 110, 4)
    )
    assert (2047 + 2016) - (2048 + 2047 - 84) + 1 == 53
    wHigh = 99 * ceil(F(16**5 + 44 * 15 * 16**7, q))
    wLow = 11 * 6 * 15 + 99 * ceil(F(16**6 + 11 * 6 * 15, q))
    assert wHigh < 19 * 16**2 and wLow < 2 * 16**3
    m = (1 + F(19 * 15, 4096)) ** 53 * (1 + F(2 * 15, 4096)) ** 84
    assert m < 2**7
    print(reserve, wHigh, wLow, log2(m) / 4)


def guard29():
    S = {slot(t, 1) for t in range(66, 92)}
    J = {slot(t, 2) for t in range(73, 81)}
    assert S.isdisjoint(J)
    assert max(t + 27 for t in range(73, 81)) < 108
    assert len(S) == 26 and len(J) == 8
    assert sum(x < 128 for x in S | J) <= 19
    assert sum(x >= 128 for x in S | J) <= 25
    assert 15808 + 128 * 109 - 29 * 1024 == 64
    assert [c for c in range(8) if 112 <= 64 + 16 * c < 160] == [3, 4, 5]
    assert 15808 + 128 * 108 <= 29 * 1024


def costs():
    eta = F(2**32, q)
    for n, x, b, k in [(48, 502, 147, 24), (8, 365, 147, 9), (40, 212, 32, 24)]:
        chi = (1 + F(1, 2**k)) ** (4 * n) * eta ** (16 * n)
        assert (chi * 8**n * 2 ** (2 * b)) ** 8 < 2 ** (7 * x)


if __name__ == "__main__":
    geometry()
    losses()
    endpoints()
    guard29()
    costs()
