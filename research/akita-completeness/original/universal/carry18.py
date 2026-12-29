from collections import defaultdict
from math import log2

q = 2**32 - 99


def step(x, y, d):
    return max(x * (16 - d), y * (15 - d)), max(x * d, y * (d + 1))


def start(k):
    a, b = 1, 0
    for _ in range(4):
        a, b = step(a, b, k % 16)
        k //= 16
    return a, b


states = defaultdict(int)
for k in range(65536):
    x, y = start(k)
    v, w = start(k + 99)
    if k + 99 < 65536:
        states[max(x, v), max(y, w)] += 1
    else:
        states[x, y] += 1
        states[v, w] += 1
for i in range(4):
    nxt = defaultdict(int)
    for (x, y), n in states.items():
        for d in range(16):
            nxt[step(x, y, d)] += n
    states = nxt
    print(len(states))
total = sum(max(x, y) * n for (x, y), n in states.items())
print(total, -log2(total / q**2))
assert total == 2202040163651789312
assert 8 * (total + 198 * q) < q**2
for k in range(4):
    span = 2 * (6 - k) + 2
    loss = (k + 2) * 2048 + span * 640 + 447 * 12
    net = 3 * 7168 - loss
    assert net >= 780
    print(k, loss, net)
assert 12 * 2**300 < 2**390
assert 2 * (2 * 32) ** 2 < q and 61**2 < 2**12
assert 31**128 < 2**640
for mask in range(1, 128):
    rows = [r for r in range(16, 23) if mask & (1 << (r - 16))]
    indices = [{4 + 8 * (r - 16) + i for r in rows} for i in range(9)]
    assert set.union(*indices) <= set(range(65))
    assert all(
        indices[i].isdisjoint(indices[j])
        for i in range(1, 8)
        for j in range(9)
        if i != j
    )
    assert max(indices[8]) not in set.union(*indices[:8])
assert 2 * (65 - 9) == 112
assert 2 * (8 - (112 - 108)) - 1 == 7
for m in range(2, 7):
    n = 5 if m <= 3 else 15 - 7 - 7 // (m - 1)
    assert n == [0, 0, 5, 5, 6, 7, 7][m]
    bits = 1024 * n
    lhs = (
        (total + 198 * q) ** bits
        * 31 ** (128 * 2 * m)
        * 61**894
        * 2 ** (3 * 2048 + 448)
    )
    assert lhs < q ** (2 * bits)
assert 12 * 7 * 2**210 < 2**224
assert 15 - 7 - 7 // 2 == 5
