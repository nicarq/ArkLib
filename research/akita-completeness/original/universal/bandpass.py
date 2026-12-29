from fractions import Fraction as F

q = 2**32 - 99
rho = F(2**32, q)
assert rho ** (300 * 128) < F(1001, 1000)
assert 14 * 1024 + 64 == 12 * 1024 + 66 * 32
assert 12 * 1024 + 77 * 32 <= 15 * 1024
pairs = [(i, i + 3) for i in (0, 1, 2, 6, 7, 8)] + [(12, 14), (13,)]
assert sorted(sum(pairs, ())) == list(range(15))
for b in range(4, 10):
    assert len({(30 + 10 * r + b) % 64 for r in range(30)}) == 30
    for j in range(64 * b, 64 * b + 64):
        assert 640 <= j + 660 < 1408
for period in (1, 2, 4):
    assert 660 % (5 * period) == 0 and 660 % 11 == 0
for j in range(64):
    indices = [
        (r, b) for r in range(30) for b in range(10) if (30 + 10 * r + b) % 64 == j
    ]
    n = len(indices)
    m = sum(r >= 15 or b >= 4 for r, b in indices)
    assert n in (4, 5) and 2 <= m <= n
    if sum(r >= 15 or (b >= 4 and r not in (12, 13)) for r, b in indices) < 3:
        assert 26 <= j < 30 and (6, j - 26) in indices
Q = q**4
opening = F(2 * 15**4, Q) ** 2 + 2 * F(15**8, Q) ** 2
assert opening + 2 * F(2**512 * 8 ** (11 * 128 * 8), q**2048) < F(1, 2**185)
eps = sum(F(1, 2**i) for i in (155, 163, 151, 257, 500, 158, 185))
floors = [[148, 124, 99], [119, 95, 82], [96, 82, 72]]
combined = sum(
    F(1, 2 ** (x + y + floors[i][j]))
    for i, x in enumerate((0, 26, 57))
    for j, y in enumerate((0, 33, 61))
)
for k in range(13):
    total = (
        F(1001, 1000) * (F(1, 2**148) + F(512, 2**160))
        + F(39, 40) ** 4096
        + F(101, 100) ** 3 * (F(1001, 1000) * combined * 2**k + F(64, 2**151) + eps)
    )
    assert total < F(1, 2 ** (143 - k))
print(
    "No high-band tests, including zero opening rows. The joint L3 bound remains below 2^(-143+k)."
)
