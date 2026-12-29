from fractions import Fraction as Q

assert __debug__
W = {j for j in range(512) if (j // 16) % 2 and j // 16 != 15}
assert len(W) == 240 and W.isdisjoint(range(192, 202))
assert W.isdisjoint(range(240, 250))
for b in range(6):
    pairs = {
        j: (512 * b + j) // 3
        for j in W
        if (512 * b + j) % 3 == 0 and set(range(j, j + 3)) <= W
    }
    hide = {c - 512 for c in pairs.values()}
    usable = {j for j in pairs if set(range(j, j + 3)).isdisjoint(hide)}
    assert len(usable) >= 40
    print(b, len(usable), len(hide & W))
    assert (len(usable) - 30 - b) * 512 >= 2000
Y = W & set(range(240, 512))
assert len(Y) >= 64
print(len(Y))
assert all(3312 <= 512 * b + j < 5712 for b in range(6, 11) for j in Y)
assert (len(Y) - 40) * 512 >= 2000
B = W & set(range(80, 272))
assert len(B) >= 80
print(len(B))
assert (len(B) - 41) * 128 >= 2000
assert Q(2 * 2 * (4096 * 6 + 6), 2**2000) < Q(1, 2**1980)
