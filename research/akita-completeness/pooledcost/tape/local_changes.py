from fractions import Fraction
from itertools import combinations

q = 2**32 - 99
for d in range(4):
    h = 8**d
    n = 8 * h
    c = 4 * (n - 1) // 7
    for v in range(-7, 8):
        bad = sum((x + c) // n != (x + v * h + c) // n for x in range(n))
        assert bad == abs(v) * h
    for w, e in ((6, 101), (7, 44)):
        cost = w * h * ((q + n - 1) // n + 1)
        bound = 36 * Fraction(cost, q) ** 256
        assert bound < Fraction(1, 2**e)
        print("digit", d, "weight", w, "cost scaled by 2^", e, float(bound * 2**e))
for k, d in ((8, 1), (5, 2)):
    for p in combinations(range(11), k):
        for h in combinations(range(11), d):
            assert any(all((i + u) % 11 not in h for i in p) for u in range(11))
print("support shifts passed")
for l in (4, 6, 8, 10):
    m = [[int(j in (i, (i + 1) % l)) for j in range(l)] for i in range(l)]
    assert all(sum((-1) ** i * m[i][j] for i in range(l)) == 0 for j in range(l))
    assert all(sum(m[i][j] for i in range(l)) == 2 for j in range(l))
    assert all(m[i][i] == 1 and not any(m[i][:i]) for i in range(l - 1))
    assert all(sum(m[i]) == 2 for i in range(l))
    for r in range(68, 109):
        labels = {(256 * r + j - 16768) // 11 % l for j in range(256)}
        assert len(labels) == l
        for u in range(11):
            assert any((256 * r + j - 16768) % 11 == u for j in range(l, 256))
    print("even cycle length", l, "all 41 physical rows covered")
