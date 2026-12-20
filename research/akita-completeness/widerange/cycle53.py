from collections import defaultdict


def groups(r, cols, slot):
    d = defaultdict(set)
    for j in cols:
        label, index = divmod(256 * r + j - 16768, 11)
        if slot < 0 or index == slot:
            d[j % 22].add(label % 16)
    return tuple(sorted({sum(1 << z for z in v) for v in d.values() if len(v) > 1}))


def active(mask, taps):
    return any(0 < (mask & t) < t for t in taps)


from fractions import Fraction as F


def misses(C, extra, limit):
    a = [groups(r, C | extra, -1) for r in range(66, 77)]
    b = [[groups(r, C, u) for r in range(66, 77)] for u in range(11)]
    missed = set()
    for m in range(32768):
        need = sum(active(m, x) for x in a) - limit
        if not any(sum(active(m, x) for x in w) >= need for w in b):
            missed.add(m)
    return missed


def strip(a):
    return set(range(64 * a + 4, 64 * a + 12))


def comp(a):
    return set(range(16, 256)) - set(range(216, 224)) - set(range(64 * a, 64 * a + 53))


def pairs(C):
    return {j for j in C if j - 176 in C}


K = set(range(153, 184))
A = set(range(64, 128)) | set(range(195, 216)) | set(range(224, 256))
for a in (0, 1, 3):
    C = comp(a)
    assert {j + (176 if a < 2 else -176) for j in strip(a)} <= C
    assert {j % 22 for j in A & C} == set(range(22)) and K <= C
    assert {j % 11 for j in pairs(C)} == set(range(11))
assert A | K <= comp(0)
C = comp(2)
B = A | set(range(16, 64))
J = set(range(181, 184))
for T in [C, C - {181}, B]:
    assert {j % 22 for j in T} == set(range(22))
    assert {j % 11 for j in pairs(T)} == set(range(11))
for j in range(256):
    l = 6 * j
    r = 6 * (j + 53)
    rows = range(l // 256, (r - 1) // 256 + 1)
    assert len(rows) <= 3 and max(rows) <= 7
    if len(rows) == 3:
        assert l % 256 >= 196
        for T in [C, C - {181}, B]:
            assert (set(range(l % 256, 256)) & T) <= pairs(T)
        assert not (set(range(l % 256, 256)) & (strip(2) | J))
    assert (
        len(
            {
                u
                for u in rows
                if any(
                    l <= 256 * u + c < r for c in strip(0) | {z + 176 for z in strip(0)}
                )
            }
        )
        <= 2
    )
print("256 near starts, four 176-pair tests and A,K,J directions")
bad = misses(C, strip(2), 1)
assert not bad & misses(C - {181}, strip(2), 1)
assert not misses(B, strip(2) | J, 3)
print("orientations needing trim", sorted(bad))
q = 2**32 - 99
d = len(K) - 12 - 4
ell = 2047 // d
zero = 2 * F(q**64 * 16**13303 * 2**8192, q**2048)
pos = 2 * F(q**64 * 16**14585, q ** (2048 - ell))
M = max(2 * 8**e * ((q + 8 ** (e + 1) - 1) // 8 ** (e + 1) + 2) for e in range(4))
loss = F(251, 250) * (
    F(1, 2**20000) + 36 * F(2**31, q) ** 256 + 54 * F(M, q) ** 256 + zero + 3 * pos
)
assert loss < F(1, 2**248)
print("dimension, ell, loss", d, ell, "<2^-248")
