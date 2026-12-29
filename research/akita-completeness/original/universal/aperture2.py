from fractions import Fraction as F
from math import gcd

q = 2**32 - 99
D = 2048
assert __debug__
assert q**D > 2**65535
assert next(i for i in range(1, 11) if pow(q, i, 11) == 1) == 5
assert gcd(1024, 5) == 1
for e in range(5):
    s = e + 1 + (e >= 3)
    if s <= 5:
        assert F(77**2, 8) ** s * F((s + 1) ** (s + 1), s**s) < q ** (s - e)
    assert e + min(s - 1, 5) <= F(7 * e, 3)


def check(pair):
    n = 128 if pair else 256
    best = {}
    for k in (
        [16 * i + h for i in range(32) for h in range(2)]
        if pair
        else range(0, 1024, 16)
    ):
        groups = []
        stride = 4 if pair else 8
        for a in range(k, k + 16, 2 if pair else 1):
            x = [
                1024 * r + p - 15808
                for p in ([a, a + 512] if pair else [a])
                for r in range(30)
                if 15808 <= 1024 * r + p < 29888
            ]
            groups.append(
                (
                    sorted(y // 128 for y in x),
                    sorted({2 * (y % 128 // 16) + y % 2 for y in x}),
                )
            )
        assert len({tuple(group) for group, c in groups}) == 1
        assert len({t for _, c in groups for t in c}) == n // 128
        rows = groups[0][0]
        H = [r for r in rows if r >= 65]
        assert H == list(range(H[0], H[-1] + 1, stride))
        m = len(H)
        assert m in ([11, 12] if pair else [5, 6])
        assert (m == 12) == (65 in H and 109 in H)
        for exterior in [False, True]:
            cost = (
                2047
                + (0 if exterior else 2048)
                + n * sum(r < 65 and (exterior or r < 33 or r >= 60) for r in rows)
            )
            if not pair and k == 416:
                cost += 255
            if not pair and k in (704, 720, 736, 752, 800, 816, 832):
                cost += 256
            for r in [5, 6, 10, 11]:
                if pair:
                    dim = m if r == 11 else r
                else:
                    dim = m - (11 - r)
                    if dim <= 0:
                        continue
                lost = min(
                    3 * min(11 * D, cost + (11 - r) * D),
                    7 * cost + (3 * D if r == 5 else 0) if r in (5, 6) else 1000000,
                )
                bits = 65535 - 32 * dim * n - lost
                best[r] = min(best.get(r, bits), bits)
                assert bits >= 258, (pair, k, m, r, dim, cost, bits)
    print("pair" if pair else "one", best)


check(False)
check(True)
assert 128 * 8 * 2**243 < 2**258
