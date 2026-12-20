from collections import Counter, defaultdict
from itertools import combinations

C = set(range(16, 128)) | set(range(195, 216)) | set(range(224, 256))
S = C | set(range(132, 140)) | set(range(181, 184))


def groups(r, uniform):
    columns = C if uniform else S
    d = defaultdict(set)
    for j in columns:
        label, slot = divmod(256 * r + j - 16768, 11)
        if not uniform or slot == 0:
            d[j % 22].add(label % 16)
    return tuple(sorted({sum(1 << z for z in v) for v in d.values() if len(v) > 1}))


def active(mask, taps):
    return any(0 < (mask & t) < t for t in taps)


lists = [(groups(r, False), groups(r, True)) for r in range(66, 77)]
counts = Counter()
for m in range(32768):
    gap = 1 + sum(active(m, u) and not active(m, v) for u, v in lists)
    counts[gap] += 1
print(counts)
cross = [
    (c, d) for c, d in combinations(C, 2) if (c - 128) % 11 == 0 and (d - c) % 22 == 0
]


def sign(mask, k):
    return (-1) ** ((mask >> (k % 16)) & 1)


def joint(mask):
    vectors = set()
    for c, d in cross:

        def u(j):
            k = (j - 128) // 11
            return sign(mask, k + 256), sign(mask, k) if k >= 0 else 0

        (a, b), (x, y) = u(c), u(d)
        vectors.add((a - x, b - y))
    return any(a * y != b * x for (a, b), (x, y) in combinations(vectors, 2))


for m in range(32768):
    gap = 1 + sum(active(m, u) and not active(m, v) for u, v in lists)
    if gap > 3:
        assert gap == 4 and (not active(m, lists[-1][1]) or joint(m))

from fractions import Fraction as F

q = 2**32 - 99
assert {c % 22 for c in C} == set(range(22))
assert cross and any(c < 128 <= d or d < 128 <= c for c, d in cross)
for j in range(256):
    assert (6 * (j + 43) - 1) // 256 <= 6
A = set(range(56, 128)) | set(range(195, 216)) | set(range(224, 256))
K = set(range(153, 184))
assert len(K) == 31
for a in (0, 1, 3):
    T = set(range(64 * a, 64 * a + 53))
    assert {j % 22 for j in A - T} == set(range(22))
    assert not K & T
assert 31 - 12 - 3 == 16
ell = 2047 // 16
zero = 2 * F(q**64 * 16**13303 * 2**8192, q**2048)
pos = 2 * F(q**64 * 16**14585, q ** (2048 - ell))
M = max(2 * 8**e * ((q + 8 ** (e + 1) - 1) // 8 ** (e + 1) + 2) for e in range(4))
loss = F(251, 250) * (
    F(1, 2**20000) + 40 * F(2**31, q) ** 256 + 120 * F(M, q) ** 256 + zero + 3 * pos
)
assert loss < F(1, 2**248)
print("through column 255, loss below 2^-248 for 0..3")
