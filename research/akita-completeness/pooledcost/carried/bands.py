from guide import root, sys, Q, up, ceil, comb, LINE, json, cache

med = root / "pooledcost/coupled/middle"
sys.path.insert(0, str(med))
sys.modules.pop("verify", None)
import verify as previous
from verify import rows, intervals, bound, sites, PAIRS, DELTA

KNOTS = [int(z) for z in (med / "hinges.txt").read_text().split()]


def direction(u):
    v = Q(246 * u, 1000)
    head = Q(1)
    moments = [Q(1)]
    for m in range(1, 7):
        moments.append(
            v
            * sum(
                comb(2 * m - 1, 2 * j - 1) * 512 ** (j - 1) * moments[m - j]
                for j in range(1, m + 1)
            )
        )
    return [
        min(
            ceil(
                max(
                    Q(
                        (x * x + y * y - s) * 4**m,
                        (max(16 * x - 8, 0) ** 2 + max(16 * y - 8, 0) ** 2) ** m,
                    )
                    for x in range(9)
                    for y in range(9)
                    if x * x + y * y > s
                )
                * moments[m]
                * LINE
                / comb(2 * m, m)
            )
            for m in range(1, 7)
        )
        for s in range(0, 128, 4)
    ]


def shifted(U, s):
    return min(
        ceil(224 * LINE * 2 * (Q(54408 * U, 1000 * 224) + Q(2427, 8)) / 256)
        if not s
        else 10**12,
        min(
            ceil(
                Q(2 * LINE * 54408 * U, h)
                + 224
                * LINE
                * max(
                    0,
                    max(
                        Q((x * x - s) * (h) - max(16 * x - 8, 0) ** 2, h)
                        for x in range(1, 9)
                    )
                    * 2,
                )
            )
            for h in range(88, 257, 8)
        ),
    )


def scalar_caps(modes):
    out = [0] * 32
    grid = list(sites(modes, True))
    for lo, hi in zip(previous.SINGLE, previous.SINGLE[1:]):
        bands = [
            [
                tuple(intervals(m, u, 0, 50, True) for m in modes)
                for u in range(lo, hi, 50)
            ]
        ]
        data = rows(med / f"uni-{lo}.txt")
        for j, (t, *weights) in enumerate(data):
            assert t == 4 * j and len(weights) == len(modes)
            out[j] = max(out[j], bound(t, weights, grid, bands)[0])
    return out


def generate():
    modes = rows(med / "pair.txt")
    solo = rows(med / "uni.txt")
    caps = scalar_caps(solo)
    grid = list(sites(modes, False))
    windows = {}
    for lo, hi, r, count in PAIRS:
        increment = 1000 if lo < 24000 else (2000 if lo < 80000 else 10000)
        data = rows(med / f"pair-{lo}.txt")
        bins = [(u, min(hi, u + increment)) for u in range(lo, hi, increment)]
        bands = [
            [
                tuple(intervals(m, v, d, 250, False) for m in modes[:count])
                for v in range(u, h, 250)
            ]
            for u, h in bins
            for d in (0, r)
        ]
        ratio = DELTA * 1000 / r
        vals = [[] for u, h in bins]
        for j, (t, *weights) in enumerate(data):
            assert t == 4 * j and len(weights) == count
            limits = bound(t, weights, grid, bands)
            for x, (a, b) in enumerate(zip(limits[::2], limits[1::2])):
                u, h = bins[x]
                if u * r < 33668 * 1000:
                    b = max(b, caps[j])
                assert a <= b
                vals[x].append(min(caps[j], ceil(a + (b - a) * ratio), KNOTS[j]))
        for (u, h), v in zip(bins, vals):
            windows[u] = h, v
    low = [(u, min(8250, u + 500)) for u in range(0, 8250, 500)]
    for u, h in low:
        windows[u] = (h, KNOTS)
    result = []
    for u, (h, v) in sorted(windows.items()):
        d = direction(h)
        x = [min(224 * v[j], 224 * d[j], shifted(h, 2 * j)) for j in range(32)]
        result.append((u, h, x))
        print(u, h, *[x[j] / 1e6 for j in (0, 5, 10, 15, 20, 25, 30)], flush=True)
    assert (
        all(a[1] == b[0] for a, b in zip(result, result[1:]))
        and result[-1][1] == 430250
    )
    return result


if __name__ == "__main__":
    assert __debug__
    with open("pairbands.json", "w") as f:
        json.dump(generate(), f)
