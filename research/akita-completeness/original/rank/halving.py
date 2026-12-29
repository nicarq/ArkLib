from fractions import Fraction as F

from fullrank import PERM, where
from globalsetup import C, Q, W, Z, assigned
from wide import R

assert __debug__
F0 = {16 * r + t for r in W for t in range(16)}
Y = sorted(i for i in F0 if i >= 240 and i not in Z)
L = list(range(16, 24))
assert len(Y) == 33 and len(L) == 8 and len(set(Z)) == 45
assert set(Z + Y + L) <= F0
assert len(set(Z + Y + L)) == len(Z + Y + L)
assert all(set(range(j, j + 3)) <= F0 for j in Z)
for a in range(2, 8):
    assert {32 * a + r for r in W}.isdisjoint(PERM | R)
for t in range(6):
    assert sorted(assigned(i)[0] for i in range(6 * t, 6 * t + 6)) == list(range(6))
assert sorted(j % 3 for j in Z[36:]) == [0] * 3 + [1] * 3 + [2] * 3
for i, j in enumerate(Z):
    assert not set(Z[:i]) & set(range(j, j + 3))
    for b in assigned(i):
        c = (b * 512 + j) // 3
        assert 3 * c == b * 512 + j and c % 512 not in Z[: i + 1]
        assert c // 16 in C
        assert any(
            where(r, c // 16) is not None and where(r, c // 16) < 64 for r in [18, 19]
        )
assert len(Q) == 120


def u(n):
    return F(1, 2**n)


z = 7 * 36 * u(320) + 3 * u(192) + 3 * u(384) + u(576)
y = 30 * u(512) + u(8 * 512 - 32 * 120)
l = 7 * u(512) + u(512 - 32 * 6)
assert 2 * (4096 * z + y + l) < u(176)
print("Z", Z)
print("Y", Y)
print("L", L)
print("C", sorted(C))
print(float(2 * (4096 * z + y + l)))
