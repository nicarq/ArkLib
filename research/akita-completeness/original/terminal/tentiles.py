from fractions import Fraction as F
from math import log2

assert __debug__
q = 2**32 - 99
Q = q**4
h = F(1, 2**16)
density = F(2**32, q) ** (18 * 128)
assert density < F("1.001")
ratio = (12 * h**3 + 9 * h**4) ** 5
det = (4 * h**3 + h**4) ** 5
shared_z = (h**2 + h**3) ** 10
mirror = (h**5 + h**6) ** 3
strong = density * (ratio + 3 * det + shared_z + 1300 * mirror + 3 * h**20)
weak = density * h**70
face = density * h**7
M = F(Q, Q - 2) ** 6
main = M * (F(6, Q * q**2) + F(385, Q**2))
assert main + F(8, Q - 2) * F(1, 2**64) + F(1, 2**192) < F(1, 2**188)
assert F(7, Q) + face < F(1, 2**110)
print(
    [
        round(log2(x.denominator) - log2(x.numerator), 3)
        for x in (ratio, det, shared_z, mirror, strong, weak, face)
    ]
)
discard = 4 * (strong * 2**64 + weak * 2**192)
print(-log2(discard))
assert discard < F(1, 2**155)


def openings():
    from tenherm import T, cost, exp, herm, upper

    _, face = herm(32, 8, 92, 1166000, 1770000 - 2 * 344960, 0, depth=12, bits=110)
    s = F(92, 10**6)
    bad = F(12, Q) * upper(s * (1770000 - 1166000 + 229712))
    extra = T(2300000) + F(12, Q) * face + discard
    print(float(bad), -log2(extra))
    assert extra * upper(F("95.3")) < 1
    v, _ = herm(32, 10, 92, 1166000, 1650000, 0)
    core = v / exp(s * (1166000 - 517 * 2240), False)
    assert core + cost(1650000, 1950000, s) + bad <= exp(F(".05"), False)


def bands():
    rows = {
        r: {
            v: 64 * r - 414 + v
            for v in range(64)
            if 0 <= 64 * r - 414 + v < 300
            and (64 * r - 414 + v) % 10 >= 4
            and (64 * r - 414 + v) // 10 in [*range(12), 14, 15]
        }
        for r in [6, 7, 8]
    }
    for r, J in rows.items():
        assert sum(v % 2 == 0 and v + 1 in J for v in J) >= 5
        for j in range(6):
            z = [sum(v >> j & 1 == t for v in J) for t in range(2)]
            assert max(z) >= 3 and (r == 6 or min(z) > 0)
    print(rows)


def partial(fresh, unknown):
    assert fresh.isdisjoint(unknown)
    for S in range(1, 64):
        if len(fresh) - len({v & ~S for v in fresh}) >= 3:
            continue
        bad = []
        for x in range(64):
            if x & S != x:
                continue
            n = sum(
                ((v & ~S) | x) not in unknown and ((v & ~S) | x) != v for v in fresh
            )
            if n < 3:
                bad.append(x)
        assert any(
            len({x >> j & 1 for x in bad}) < 2 for j in range(6) if S >> j & 1
        ), (S, bad)


if __name__ == "__main__":
    partial(set(range(34, 40)) | set(range(44, 50)), set(range(54, 60)))
    for r, choices in [
        (6, [(0, 1), (0, 2), (1, 2)]),
        (7, [(3, 4), (4, 5), (4, 7), (5, 8), (6, 7, 8)]),
        (8, [(10, 12), (10, 13), (11, 12), (12, 15), (13, 14), (14, 15)]),
        (9, [(16, 17), (16, 19), (17, 18), (18, 21), (19, 20), (19, 21)]),
    ]:
        base = 64 * r - 414
        A = {
            v: (v + base) // 10
            for v in range(64)
            if (v + base) % 10 >= 4 and v + base >= 0
        }
        for y in choices:
            J = {v for v in A if A[v] in y}
            assert sum(v % 2 == 0 and v + 1 in J for v in J) >= 5
            partial(J, set(A) - J)
            print(
                r,
                y,
                [
                    (j, t)
                    for j in range(6)
                    for t in range(2)
                    if not any(v >> j & 1 == t for v in J)
                ],
            )
    openings()
    bands()
