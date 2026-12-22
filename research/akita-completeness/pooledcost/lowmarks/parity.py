from fractions import Fraction as F
from itertools import combinations, product
from math import comb

b = 2**98
q = F(246, 1000)
lam = F(comb(126, 31), b)
r = F(93, 16) * (1 - F(3, 2) * q) + F(5, 2) * F(122, 16) * (lam * F(29, 124)) ** 3
s = F(93, 16) - F(7, 2) * q * F(31, 16)
print("same parity", float(r), "mixed", float(s))
assert min(r, s) > F(3834, 1000)
P = 3196 * (1 - F(235 + 102, 2000)) + 413 * min(r, s)
print("credit", float(P))
assert P > 4241
checked = bad = 0
for lane in product([1, 2, 3], repeat=3):
    mx = len({t % 2 for t in lane}) > 1
    for used in product((0, 1), repeat=3):
        z = sum(used)
        for off in [0, 4]:
            prob = F(
                sum(
                    (off + sum(u * x * y for u, x, y in zip(used, lane, sign))) % 8 != 0
                    for sign in product((-1, 1), repeat=3)
                ),
                8,
            )
            old = z - F(3, 2) * comb(z, 2) + F(5, 2) * (z == 3)
            if prob < old:
                if not bad:
                    print("failed original", lane, used, off, prob, old)
                bad += 1
            new = (
                z
                - sum(
                    (F(3, 2) if (lane[i] - lane[j]) % 2 == 0 else 1) * used[i] * used[j]
                    for i, j in combinations(range(3), 2)
                )
                + (F(5, 2) if z == 3 and not mx else 0)
            )
            assert new <= prob
            checked += 1
print("checked", checked, "old failures", bad)
assert (checked, bad) == (432, 24)
