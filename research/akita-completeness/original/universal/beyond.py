from fractions import Fraction as F
from math import comb

assert __debug__


def t3(L):
    return {512 * b + j for b in range(1, 8) for j in L}


def t4(L):
    return {256 * b + j for b in range(2, 7) for j in L}


Z4 = list(range(128, 170, 2))
D3 = [d for d in range(544, 553) if d % 7 != 6][:6]
F3 = t4([(1108 + d) % 256 for d in D3])
I3 = set(D3) | {d + 672 for d in D3}
V4 = set(range(128, 170))
G4 = {128 * r + j // 2 for r in range(4) for j in Z4}
G4B = {272 + c for c in G4 if 272 + c >= 512}
delay = list(range(11, 19))
Delay = t3(delay)
hold = t4(range(22, 38))
S4 = G4B | I3 | F3 | t4(V4) | Delay | hold
assert t4(V4).isdisjoint(G4B | I3 | F3 | Delay | hold)
assert Delay.isdisjoint(I3 | F3 | hold)
assert I3.isdisjoint(F3)
options = [j for j in range(84, 244) if t4([j]).isdisjoint(I3 | F3 | t4(V4) | Delay)]
Y4 = [j for j in options if all((256 * r + j - 1108) % 7 != 6 for r in (4, 5, 6))][:16]
V4.update(Y4)
B4 = [j for j in range(180) if t4([j]).isdisjoint(I3 | F3 | t4(V4) | Delay)][:11]
assert t4(Y4 + B4).isdisjoint(I3 | F3 | Delay)
S4.update(t4(V4 | set(B4)))
J2 = [j for j in range(1808, 2320) if ({j} | t3([(3312 + j) % 512])).isdisjoint(S4)][:6]
F2 = t3([(3312 + j) % 512 for j in J2])
S3 = S4 | F2 | set(J2)
Y3 = [j for j in range(336, 512) if t3([j]).isdisjoint(S3)][:23]
L3 = [j for j in range(80) if t3([j]).isdisjoint(S3)][:8]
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
    for b in [1, 2, 3] if r == 29 else [0, 1, 2, 3]:

        def options(j, r=r, done=frozenset(done)):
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
assert len(Bits) == 11 and len(Hs) == 28 and len(Q) == 2254
assert len(J) == 42 and t3(J).isdisjoint(S3 | G)
assert all(sorted(J)[i] % 3 == i % 3 for i in range(42))
assert len(Y3) == 23 and len(L3) == 8 and len(J2) == 6
assert set(J2).isdisjoint(F2)
assert all(3312 + j >= 5120 and 3312 + j < 5632 for j in J2)
assert len(Z4) == 21 and len(G4) == 84
assert all(j not in G4 for j in delay)
assert all(272 + j < 512 for j in delay)
assert all(
    0 <= 512 * r + j - 3312 < 2400 and (512 * r + j - 3312) // 8 not in range(120, 140)
    for r in (6, 8, 9, 10)
    for j in Y3
)
assert all(
    0 <= 512 * r + j - 3312 < 2400 and (512 * r + j - 3312) // 8 not in range(120, 140)
    for r in (6, 7, 8, 9, 10)
    for j in range(336, 512)
)
assert len(D3) == 6 and len(B4) == 11 and len(Y4) == 16
assert set(J2).isdisjoint(S4 | t3(Y3 + L3)) and F2.isdisjoint(S4 | t3(Y3 + L3))
assert t3(Y3 + L3).isdisjoint(S4)
assert F(5, 4) ** 128 < 2**42
print("exterior reserve", len(Reserve), "smallest early set", min(map(len, Hs)))


def shrink(m, r, k):
    d = m * 128 * r
    for i in range(k):
        d = r * d // (r + 1)
    return d


def price():
    p = lambda n: F(1, 2**n)
    for h in (1, 2, 3):
        d = 1792 * h
        for i in range(10):
            d = 2 * d // 3
        assert 4 * 320 * h - 32 * d >= 270
    for m, r, k, l, b in [
        (7, 4, 17, 6, 512),
        (7, 1, 6, 2, 512),
        (1, 1, 4, 2, 512),
        (5, 4, 15, 6, 512),
        (5, 3, 11, 5, 598),
        (2, 1, 4, 2, 598),
        (5, 1, 7, 3, 128),
        (1, 1, 7, 3, 128),
    ]:
        n = l * b - 32 * shrink(m, r, k)
        print(m, r, k, l, "margin", n)
        assert n >= 200
    assert 40 * 4 - 128 == 32
    assert 4 * 80 - 128 >= 192
    d = 512
    for i in range(14):
        d = 4 * d // 5
    assert 8 * 128 - 32 * d >= 300
    for v in range(6):
        positions = [
            j
            for j in range(272, 510)
            if (512 * v + j) % 3 == 0 and j not in range(432, 440)
        ]
        assert len(positions) >= 76
        assert 320 * len(positions) - 11 * (255 + 128 + 5 * 128) - 4096 >= 8000
    assert 44 == sum(1 for j in range(168, 256) if j % 8 >= 4)
    assert comb(127, 5) * p(5 * 39) + p(5 * 128) < p(165)
    assert 7 * 2 ** (32 * 4 + 640) * F(1, (2**32 - 99) ** 128) < p(3000)
    assert min(4 * (13 * 64 * s - 132) - 2048 * s for s in [1, 2]) >= 256
    assert 2**31 * p(200) + p(158) + p(181) + 8 * p(160) + 8 * p(165) < p(155)
    print("joint price below 2^-155")


price()
