from stronger import *


def stamp(i):
    start = 16768 + 11 * i
    rows = {(start + j) // 256 for j in range(11)}
    e1 = mask(2 * r + j for j in (0, 1) for r in rows)
    low = mask(3 * (start + j) for j in range(11))
    low |= sum(W[r % 8] for r in rows if r < 109)
    middle = mask(3 * (start + j) + 1 for j in range(11))
    return low, middle, e1


@lru_cache(None)
def combine(i, j, r, tag):
    l, m, e = stamp(i)
    if j >= 0:
        u, v, h = stamp(j)
        l |= u
        m |= v
        e |= h
    l |= W[r % 8]
    if not tag:
        l |= W[3] | W[4] | (1 << 22)
    if r < 27:
        l |= 1 << 22
    elif r < 55:
        l |= 1 << 23
    elif i >= 384:
        l |= 1 << 24
    actual = {i} if j < 0 else {i, j}
    best = [0] * 64
    for q, ms in [
        (9519, l),
        (9333, TAIL if tag else 0),
        (8231, e),
        (7801, m),
        (1888, mask(range(6, 10))),
    ] + [
        x
        for k in actual
        for x in bands(False, int(k >= 256)) + coverage(k // 128, False)
    ]:
        while ms:
            bit = ms & -ms
            s = bit.bit_length() - 1
            best[s] = max(best[s], q)
            ms -= bit
    return 16 * sum(best) + 8 * max(0, 2266 - best[52])
