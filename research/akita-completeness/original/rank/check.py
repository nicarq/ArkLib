from fractions import Fraction as F

u = lambda n: F(1, 2**n)
q = 2**32 - 99
assert q % 8 == 5 and all(q % j for j in range(2, 65537))


def opts(b, r, j, J):
    c = 64 * r + j // 2
    raws = [s * 256 + c - 1108 for s in [4, 5, 6]]
    return [
        p
        for p in raws
        if 0 <= p < 672
        and p % 7 != 6
        and c - 128 * (b % 2) not in J
        and all(p + 672 * t - 128 * b not in J for t in [0, 1])
    ]


for b in range(8):
    for r in range(4):
        contest = r == 1 + 2 * (b % 2)
        J = set(range(48, 128)) - (set(range(88, 96)) if contest else set())
        clean = [j for j in sorted(J) if j % 2 == 0 and j + 1 in J and opts(b, r, j, J)]
        n = 8 if contest else 11
        assert len(clean) >= n
        print("T5", b, r, "slots", clean[:n])
J = set(range(168, 244)) - set(range(212, 224))
L = set(range(12)) | set(range(24, 36)) | set(range(48, 52))
assert not L & {j + 12 for j in L}
for r in range(4):
    for c in range(128 * r + 84, 128 * r + 96):
        assert c % 256 not in J and 2 * c % 256 in J and (2 * c + 1) % 256 in J
for h, w, d in [(1, 672, 0), (3, 672, 1)]:
    A = {s * 256 + j - 1108 for s in [4, 5, 6] for j in range(180, 244)}
    B = {h * 256 + j - d * w for j in range(180, 244)}
    assert min(A | B) >= 0 and max(A | B) < 672
    assert not {j // 7 for j in A} & {j // 7 for j in B}
for bits, k in [(5, 6), (6, 5)]:
    assert bits * k == 30
    assert u(bits * 64 - 256) * F(5, 4) ** 128 < 1
for base, m in [(16, 8), (32, 7), (64, 6)]:
    q = 2**32 - 99
    hi = min(q // 2, (base // 2 - 1) * sum(base**i for i in range(m)))
    lo = hi - q + 1
    if base == 16:
        assert lo >= -8 * sum(16**i for i in range(8))
    else:
        assert lo >= -(2**31) and hi < 2**31

        def top(x, m=m, base=base):
            for i in range(m - 1):
                x = (x + base // 2) // base
            return x

        assert top(-(2**31)) == -2 and top(2**31 - 1) == 2
assert 2 * 38400 * 99 < 2**32
assert 5184 * 4 - 32 * 640 == 256
assert 4160 * 4 - 32 * 512 == 256
assert 6848 - 128 - 5 * 512 == 4160
assert 1152 * 4 - 32 * 128 >= 256
assert 16 - 4 - 1 - 2 > 8 and 22 - 4 - 1 - 2 - 3 > 11
assert 22 - 6 - 3 > 12 and 22 - 6 - 2 - 2 - 7 - 2 >= 3
cost = (
    2 * (9 + 8 * 6 + 14 * 3 + 16 * 3 + 4) * u(256)
    + 2 * 14 * u(192)
    + 2 * 4096 * (14 * 4 * 12 + 16 * 4 * 11) * u(320)
)
print(float(cost), float(u(187)))
assert cost < u(187)
