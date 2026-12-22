from total import *
from slice_check import cells, budget
from b0mid import middle as second_gain


@lru_cache(None)
def coverage(b, eight):
    result = []
    for j in range(8) if eight else [b]:
        for c, n, t in cells(j):
            if n < 2:
                continue
            u, v = budget(n, t)
            val = 9520 - ceil(u + F(14336, 2**199))
            result.append((val, mask([3 * c])))
            if n - t >= 3:
                result.append((second_gain(n - t), mask([3 * c + 1])))
    return result


@lru_cache(None)
def score(b, eight, lo, mid, e1, tag):
    e = int(b >= 2 or eight)
    left = ALL
    used = 0
    allmarks = [
        (9519, lo),
        (9333, TAIL if tag else 0),
        (8231, e1),
        (7801, mid),
        *bands(eight, e),
        (1888, mask(range(6, 10))),
        *coverage(b, eight),
    ]
    for val, m in sorted(allmarks, reverse=True):
        used += 16 * val * (m & left).bit_count()
        left &= ~m
    if left & PARTIAL:
        used += 8 * 2266
    return used


def gains(eight):
    for i in range(256, 384) if eight else range(1024):
        b = i // 128
        start = 16768 + 11 * i
        rows = {(start + j) // 256 for j in range(11)}
        e1 = mask(2 * r + j for j in (0, 1) for r in rows)
        low = mask(3 * (start + j) for j in range(11))
        middle = mask(3 * (start + j) + 1 for j in range(11))
        live = {r % 8 for r in rows if r < 109}
        low |= sum(W[r] for r in live)
        for r in range(60):
            for free in (False, True):
                w = low | W[r % 8]
                if not free:
                    w |= W[3] | W[4] | (1 << 22)
                if r < 27:
                    w |= 1 << 22
                elif r < 55:
                    w |= 1 << 23
                elif b >= 3 and not eight:
                    w |= 1 << 24
                for extra in range(8) if eight and len(live) == 1 else [-1]:
                    if extra in live:
                        continue
                    m = w if extra < 0 else w | W[extra]
                    yield score(b, eight, m, middle, e1, free), i, r, free, extra


if __name__ == "__main__":
    from collections import defaultdict

    for b in range(8):
        print("B0", b, [(val, x.bit_length() - 1) for val, x in coverage(b, False)])
    results = []
    for flag in [False, True]:
        d = defaultdict(lambda: 10**8)
        v = list(gains(flag))
        print(flag, len(v), min(v))
        for g, i, *_ in v:
            d[i] = min(d[i], g)
        print(sorted(d.items(), key=lambda x: x[1])[:10])
        results.append(min(v)[0])
    v = min(results)
    error = FIRST * v + SECOND * 16 * sum(g for _, g in A1)
    print(
        "gain",
        v,
        "error",
        ceil(error),
        "raw",
        ceil(C - v + error),
        "selected",
        ceil((C - v + error / P0) / P1),
    )
