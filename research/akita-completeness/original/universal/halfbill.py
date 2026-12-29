from functools import cache
from math import log2

from spectralbill import ONE, UNIT, Q, log_upper, power, product, scale, setup

assert __debug__


def half():
    hist = [1]
    for j in range(64):
        w = 1 if j % 4 == 0 else 2
        z = [0] * (len(hist) + 64 * w)
        for k in range(-8, 8):
            for i, v in enumerate(hist):
                z[i + w * k * k] += v
        hist = z
    assert sum(hist) == 2**256
    assert sum(i * v for i, v in enumerate(hist)) == 2408 * 2**256
    k = 7168
    mass = 0
    while mass + hist[k] <= 2**96:
        mass += hist[k]
        k -= 1
    hist = hist[: k + 1]
    return [sum(hist[max(0, i - 49) : i + 1]) for i in range(0, k + 50, 50)], k


m, cutoff = half()
print("cutoff", cutoff)
H, D = setup(26, 11, 5, 12, 4, 4)
base = Q(21 * 150 * scale + 1200 * H, 26 * scale)


def check(t, delta):
    L = [max(0, round((256 - log2(v) - delta) * UNIT / (2 * t))) for v in m]
    mode = m.index(max(m))
    L[:mode] = [0] * mode
    assert L == sorted(L)
    h = log_upper(sum(v * power(Q(2 * t * s, UNIT)) for s, v in zip(L, m)), ONE << 256)
    fee = Q(19 * 150 * scale + 152 * h, t * scale)
    J = product(L, L)

    @cache
    def score(n, y):
        return max(D(n, y + i) - a for i, a in enumerate(J))

    out = []
    for k in [0, 1]:
        for n in range(1, 5):
            low, high = 0, 1300
            while high - low > 1:
                mid = (low + high) // 2
                if (base + fee) / 512 + Q((score if k else D)(n, mid), UNIT) <= Q(
                    39, 40
                ):
                    low = mid
                else:
                    high = mid
            out.append(50 * low)
    assert cutoff == 6540 and h == 33498901 and H == 107387904
    assert out[:7] == [47650, 42800, 37950, 33100, 41400, 36550, 31450]
    print(t, delta, h, float(fee), out[:7])
    return h, fee, score


h, fee, score = check(45, 8)
all_tiles = [
    (30 + 10 * r + b) % 64
    for r in (*range(6), 10, 11, 12, 13, *range(16, 23))
    for b in range(10)
]
assert (
    max(
        all_tiles.count((30 + 10 * r + b) % 64) for r in range(23, 29) for b in range(4)
    )
    <= 3
)
assert Q(2**32, 2**32 - 99) ** 64 < Q(1001, 1000)
assert Q(59, 2**149) + Q(1, 2**319) + Q(3003, 1000) * (
    Q(1200, 2**160) + Q(1, 2**151)
) + Q(1, 2**151) + Q(1001, 1000) * (Q(304, 2**160) + Q(1, 2**150)) + Q(
    39, 40
) ** 4096 < Q(1, 2**143)
