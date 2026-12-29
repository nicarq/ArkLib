from fractions import Fraction as F

assert __debug__
q = 2**32 - 99


def u(n):
    return F(1, 2**n)


def groups(w):
    return [[i for i in range(300) if (414 + i) % 64 // w == j] for j in range(64 // w)]


def bound(m, f):
    total = F(0)
    for r in range(257):
        for s in range(129 if f else 1):
            if not r + s:
                continue
            charge = 32 * ((5 * r if r < 256 else 2044) + 2 * s - 1)
            exp = max(4 * m * r, f * s) - charge
            assert exp >= 160
            total += 8 * u(min(300, exp))
    return total


def raw_T1(j, s):
    return j + 64 * (110 * s // 4)


def selected(J):
    return {raw_T1(j, s) // 64 for j in J for s in range(4)}


def pair(j):
    return {2 * j, 2 * j + 1}


h80 = bound(80, 0)
h92 = bound(92, 216)
assert h80 < u(188) and h92 < u(171)
assert F(2**32, q) ** (110 * 2048 + 1024) < 2
assert 256 * 3 * 16 == 12288
assert 12288 + 110 * 4 * 128 * 8 // 128 == 15808
assert 15808 + 110 * 128 == 29 * 1024 + 192
assert 192 + 4 * 8 + 16 * 8 + 8 * 8 + 2 * 8 == 432
assert 432 + 256 == 688
assert sum(map(len, groups(1))) == 300
for g in groups(1):
    assert len(g) in (4, 5)
    assert len({i % 10 for i in g}) == len(g)
    assert len({i % 2 for i in g}) == 1
for w in (1, 2):
    for G in groups(w):
        assert len({i % 10 for i in G}) == len(G)
A = set(range(512, 592))
C = set(range(1024, 1116))
assert {j // 512 for j in A} == {1} and {j // 512 for j in C} == {2}
assert all(0 <= raw_T1(j, s) < 110 * 64 for j in A | C for s in range(4))
I = selected(A | C)
for b in range(15, 29):
    candidates = {(b * 1024 + j - 15808) // 128 for j in range(512, 1024)}
    if not I & candidates:
        I.add(min(candidates))
print("parity sample T1 set", len(I), sorted(I))
assert 2 * (2 * h80 + h92 + 14 * u(512) + u(176 * 128)) < u(169)


def design(G):
    blocks = sorted({i // 10 for i in G})
    fixed = sum(i // 10 < 15 for i in G)
    mask = {1024 * (i % 10) + j for i in G if i // 10 == 29 for j in range(224, 352)}
    J = [
        j
        for j in range(128, 1728)
        if not pair(j) & mask
        and (29 not in blocks or not 32 <= j % 512 < 96)
        and all((15808 + 2 * raw_T1(j, s)) // 1024 not in blocks for s in range(4))
    ]
    assert len(J) >= 256
    J = J[:80]
    active = {b: [i % 10 for i in G if i // 10 == b] for b in blocks}
    chosen = selected(J)
    assert len(chosen) <= 12
    blocked = {j for d in J for j in pair(d)}
    assert min(blocked) >= 256 and not mask & blocked
    order = ([29] if 29 in blocks else []) + [b for b in blocks if 15 <= b < 29]
    prior = fixed
    for b in order:
        bands = active[b]
        n = len(bands)
        assert n <= 8 and len(set(bands)) == n
        if b == 29:
            assert fixed <= 16
            L = list(range(64, 192))
        else:
            L = [
                j
                for j in range(512, 1024)
                if not any(1024 * a + j in blocked for a in bands)
            ][:160]
            assert len(L) == 160
        assert not {a * 1024 + j for a in bands for j in L} & (blocked | mask)
        assert all(0 <= b * 1024 + j - 15808 < 110 * 128 for j in L)
        chosen.update((b * 1024 + j - 15808) // 128 for j in L)
        for factor in (64, 128):
            assert 4 * (factor * len(L) - 255 - prior * 128) - 32 * factor * n >= 256
        prior += n
    assert prior == len(G)
    return J, active, order, chosen


for w in (4, 8):
    for num, G in enumerate(groups(w)):
        J, active, order, chosen = design(G)
        print(
            "width",
            8 * w,
            "group",
            num,
            "products",
            len(G),
            "T1 selected",
            len(chosen),
            "starts J",
            J[0],
            J[-1],
        )
        assert len(chosen) <= 18
assert 2 * 24 * (2 * h80 + 3 * 8 * u(256)) < u(181)
