assert __debug__


def t3(L):
    return {512 * b + j for b in range(1, 8) for j in L}


fresh = [66, 70, 71, 72, 74, 75, 76, 77, 80, 81, 88, 89, 96, 97, 104, 105, 108]
donors = (1, 8, 14, 20)
D3 = [d for d in range(560, 569) if d % 7 != 6][:6]
I3 = set(D3) | {d + 672 for d in D3}
J2 = [j for j in range(1840, 2320) if ({j} | t3([(3312 + j) % 512])).isdisjoint(I3)][:6]
F2 = t3([(3312 + j) % 512 for j in J2])
S3 = I3 | F2 | set(J2)
pivot = {}
for r, s in zip(range(6, 12), (*donors, 27, 29)):
    if s is None:
        assert r in (7, 8, 9)
        continue
    A = [
        j for j in range(64 if r == 11 else 272, 512) if (512 * r + j - 3312) // 80 == s
    ]
    if r < 11:
        assert len(A) >= 35
        assert 4 * (len(A) * 64 - 255 - 128 - 10 * 128) - 2048 >= 256
    pivot[r] = [j for j in A if t3([j]).isdisjoint(S3)][:8]
    assert len(pivot[r]) == 8
    S3.update(t3(pivot[r]))
clean = [j for j in range(192, 510) if t3([j]).isdisjoint(S3)]


def choices(j):
    L = [(512 * b + j) // 3 for b in range(6) if (512 * b + j) % 3 == 0]
    G = {1024 * a + c for a in range(4) for c in L if 1024 * a + c >= 512}
    for c in L:
        options = []
        for r in range(24, 29):
            v = 1024 * r + c - 15808
            if v // 128 not in fresh:
                continue
            d = v - (55 if v < 128 * 82 else 82) * 128
            v = {d & ~1, d | 1} - set(range(512))
            options.append((len(v - S3), r, v))
        if not options:
            return set(range(4096))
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
L = [
    j
    for j in range(1280, 3456, 2)
    if {j, j + 1} <= Q and {55 + j // 128, 82 + j // 128} <= set(fresh)
]
Hs = []
h = 1
for r in [29, 23, 24, 26, 27, 28, 25]:
    done = set()
    for b in [1, 2, 3] if r == 29 else [0, 1, 2, 3]:

        def options(j, r=r, done=done):
            p = 1024 * r + j - 15808
            a = p - 128 * (55 if p < 128 * 82 else 82)
            return ({1024 * i + j for i in done} | {a, a ^ 1}) & Q

        J0 = [
            j
            for j in range(1024)
            if (1024 * r + j - 15808) // 128 in fresh and 1024 * b + j in Q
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
assert len(Bits) >= 11 and len(Hs) == 28 and len(Q) >= 1800
assert len(J) == 42 and t3(J).isdisjoint(S3 | G)
assert all(sorted(J)[i] % 3 == i % 3 for i in range(42))
assert len(J2) == 6
assert set(J2).isdisjoint(F2)
assert all(3312 + j >= 5120 + 32 and 3312 + j < 5632 for j in J2)
assert set(J2).isdisjoint(F2 | I3)
assert len(D3) == 6 and len(I3) == 12 and len(Late) == 160

for r in range(6):
    C = [
        (512 * r + j) // 3
        for j in range(272, 510)
        if j not in range(432, 472) and (512 * r + j) % 3 == 0
    ]
    cols = [
        c
        for c in C
        if any((1024 * k + c - 15808) // 128 in fresh for k in range(24, 29))
    ]
    assert 320 * len(cols) - 11 * (255 + 128 + 5 * 128) - 4096 >= 220
assert len(fresh) == 17
for r in range(24, 29):
    assert all((1024 * r + j - 15808) // 128 in fresh for j in range(448, 576))
    for axis in range(6, 10):
        assert {j >> axis & 1 for j in (448, 512)} == {0, 1}
assert all((j - 2400) // 8 in range(230, 300) for j in range(4240, 4800))
assert 4 * (560 * 64 - 30000 - 30 * 128) - 4096 > 3000
assert len(Late) == 160
assert len({s for s in donors if s is not None}) == sum(s is not None for s in donors)
assert all(s is None or s in range(23) for s in donors)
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
