from fractions import Fraction as F

assert __debug__


def t3(L):
    return {512 * b + j for b in range(1, 8) for j in L}


D3 = [d for d in range(560, 672) if d % 7 != 6]
I3 = set(D3) | {d + 672 for d in D3}
S4 = I3 | set(range(512, 560)) | set(range(1008, 1232))
J2 = [
    j
    for j in range(1840, 2320)
    if j % 512 not in range(6, 14) and ({j} | t3([(3312 + j) % 512])).isdisjoint(S4)
][:6]
F2 = t3([(3312 + j) % 512 for j in J2])
S3 = S4 | F2 | set(J2)
Y3 = [j for j in range(336, 512) if t3([j]).isdisjoint(S3)][:8]
L3 = list(range(6, 14))
S3.update(t3(Y3 + L3))
clean = [j for j in range(510) if t3([j]).isdisjoint(S3)]


def choices(j):
    L = [(512 * b + j) // 3 for b in range(6) if (512 * b + j) % 3 == 0]
    G = {1024 * a + c for a in range(4) for c in L if 1024 * a + c >= 512}
    for c in L:
        options = []
        for r in range(24, 29):
            v = 1024 * r + c - 15808
            d = v - (55 if v < 128 * 82 else 82) * 128
            v = {d & ~1, d | 1} - set(range(512))
            options.append((len(v - S3), r, v))
        _, r, v = min(options)
        G.update(v)
    return G


pairs = [i for i in range(0, 510, 3) if set(range(i, i + 3)) <= set(clean)]
best = []
for i in pairs:
    J = set(range(i, i + 3))
    G = set.union(*(choices(j) for j in J))
    if t3(J) & G:
        continue
    best.append((len(G - S3), i, G))
best.sort()
J = set()
G = set()
for n, i, g in best:
    if len(J) >= 42:
        break
    k = J | set(range(i, i + 3))
    if t3(k) & (G | g):
        continue
    G.update(g)
    J = k
Reserve = S3 | G | t3(J | {j + e for j in J for e in (1, 2)})
Q = set(range(512, 4096)) - Reserve
L = [j for j in range(1280, 3456, 2) if {j, j + 1} <= Q]
Hs = []
h = 1
for r in [29, 23, 24, 26, 27, 28, 25]:
    done = set()
    for b in [2, 3] if r == 29 else [0, 1, 2, 3]:

        def options(j, r=r, done=done):
            p = 1024 * r + j - 15808
            a = p - 128 * (55 if p < 128 * 82 else 82)
            return ({1024 * i + j for i in done} | {a, a ^ 1}) & Q

        J0 = [
            j
            for j in range(1024)
            if 24128 <= 1024 * r + j < 29888 and 1024 * b + j in Q
        ]
        W = set()
        R = set()
        while len(W) < 25 + 2 * h:
            j = min(
                (j for j in J0 if not options(j) & W and 1024 * b + j not in (R | W)),
                key=lambda j: len(options(j) - R),
            )
            W.add(1024 * b + j)
            R.update(options(j))
        assert len(W) == 25 + 2 * h and W.isdisjoint(R)
        assert (
            min(4 * (64 * len(W) * s - 1022 - 128 * h) - 2048 * s for s in (1, 2))
            >= 250
        )
        Hs.append(Q - (R | W))
        h += 1
        done.add(b)

Bits = {j for j in range(512, 688) if j % 8 >= 4 and j in Q}
Late = set(L[:80]) | {j + 1 for j in L[:80]}
Hs.append(Q - Bits - set(range(752, 848)) - Late)
assert len(Bits) >= 11 and len(Hs) == 27 and len(Q) >= 1800
assert len(J) == 42 and t3(J).isdisjoint(S3 | G)
assert all(sorted(J)[i] % 3 == i % 3 for i in range(42))
assert len(Y3) == 8 and len(L3) == 8 and len(J2) == 6
assert set(J2).isdisjoint(F2)
U0 = set(range(1024, 1216)) - (
    G | t3(J | {j + e for j in J for e in (1, 2)}) | t3(L3 + Y3) | F2
)
assert h == 27 and len(U0) >= 79
W1 = set(sorted(U0)[:79])
R1 = set()
for v in W1:
    j = v - 1024
    p = 1024 * 29 + j - 15808
    a = p - 128 * 82
    R1.update({a, a ^ 1} | {1024 * i + j for i in (0, 2, 3)})
Hs.insert(-1, Q - R1)
assert min(4 * (64 * len(W1) * s - 1022 - 128 * h) - 2048 * s for s in (1, 2)) >= 250
assert len(Hs) == 28 and len(Late) == 160
assert set(J2).isdisjoint(F2 | I3 | W1 | t3(Y3 + L3))
assert t3(Y3 + L3).isdisjoint(I3 | F2 | W1)
assert not set(Y3) & set(L3)
assert t3(Y3).isdisjoint(S4)
assert F2.isdisjoint(S4)
assert all(3312 + j >= 5120 + 32 and 3312 + j < 5632 for j in J2)
assert len(D3) == 96 and len(I3) == 192
hidden = set(range(336, 560)) | set(range(1008, 1232))
assert (Q | t3(J) | set(J2) | t3(Y3) | I3).isdisjoint(hidden)
assert F(5, 4) ** 128 < 2**42
assert all(
    5 * (96 * 64 * s - 32 * 128 - 128 - 7 * 128) - 4096 * s - 16 * 42 >= 352
    for s in (1, 2)
)
for bit in range(9):
    for val in range(2):
        assert (
            any(
                j >= 32 and all((a >> bit) & 1 == val for a in range(j, j + 64))
                for j in range(0, 512, 64)
            )
            or bit < 6
        )
print(
    "reserve",
    len(Reserve),
    "Q",
    len(Q),
    "min early",
    min(map(len, Hs)),
    "bits",
    len(Bits),
)
