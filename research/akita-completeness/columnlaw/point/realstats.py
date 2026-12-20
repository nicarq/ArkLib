"""Statistics of real T2 cells over the L1 opening point at a fixed setup (output of realcells).

Reference cell: 128 independent uniform balanced base-16 digits with packing weights 1, 2, 2, 2,
mean 4816 and variance (1513/4) * 416 = 157352.
"""
import math
import sys

MEAN, VAR = 4816.0, 1513 / 4 * 416
THIRD = None


def reference_moments():
    sq = [d * d for d in range(-8, 8)]
    mu = sum(sq) / 16
    c = [sum((v - mu) ** r for v in sq) / 16 for r in (2, 3, 4)]
    n1, n2 = 32, 96
    var = (n1 + 4 * n2) * c[0]
    third = (n1 + 8 * n2) * c[1]
    fourth = (n1 + 16 * n2) * (c[2] - 3 * c[0] ** 2) + 3 * var**2
    return var, third, fourth


def main(path):
    rows = {14: [], 15: []}
    for line in open(path):
        f = line.split()
        rows[int(f[0])].append([int(v) for v in f[1:]])
    var, third, fourth = reference_moments()
    assert abs(var - VAR) < 1e-6
    print(f"reference cell: mean {MEAN:.0f} sd {math.sqrt(var):.1f} "
          f"skewness {third/var**1.5:.4f} kurtosis {fourth/var**2:.4f}")
    for block, data in rows.items():
        n = len(data)
        cells = list(zip(*data))
        means = [sum(c) / n for c in cells]
        sds = [math.sqrt(sum((v - m) ** 2 for v in c) / (n - 1)) for c, m in zip(cells, means)]
        se = math.sqrt(var / n)
        zmax = max(abs(m - MEAN) / se for m in means)
        pooled = [v for c in cells for v in c]
        pm = sum(pooled) / len(pooled)
        pc = [sum((v - pm) ** r for v in pooled) / len(pooled) for r in (2, 3, 4)]
        print(f"\nblock {block}: {n} points, {len(cells)} cells")
        print(f"  pooled mean {pm:.1f} sd {math.sqrt(pc[0]):.1f} skewness {pc[1]/pc[0]**1.5:.4f} "
              f"kurtosis {pc[2]/pc[0]**2:.4f}")
        print(f"  per-cell means: min {min(means):.1f} max {max(means):.1f}, "
              f"largest |z| {zmax:.2f} over {len(cells)} cells (standard error {se:.1f})")
        print(f"  per-cell sds: min {min(sds):.1f} max {max(sds):.1f}")
        for label, pick in (("rows 0-3", range(0, 32)), ("rows 4-9", range(32, 80)),
                            ("plane 0", range(0, 80, 8)), ("plane 7", range(7, 80, 8))):
            vals = [v for i in pick for v in cells[i]]
            m = sum(vals) / len(vals)
            s = math.sqrt(sum((v - m) ** 2 for v in vals) / len(vals))
            print(f"  {label}: mean {m:.1f} sd {s:.1f}")
        corr = []
        for i in range(0, 80, 7):
            for j in range(i + 1, 80, 11):
                c = sum((a - means[i]) * (b - means[j]) for a, b in zip(cells[i], cells[j])) / (n - 1)
                corr.append(c / (sds[i] * sds[j]))
        print(f"  {len(corr)} cell pairs: mean correlation {sum(corr)/len(corr):+.4f}, "
              f"largest |correlation| {max(abs(c) for c in corr):.3f} "
              f"(noise level {1/math.sqrt(n):.3f})")
        column = [sum(r[8 * a + 3] for a in (0, 4, 8)) for r in data]
        cm = sum(column) / n
        cs = math.sqrt(sum((v - cm) ** 2 for v in column) / (n - 1))
        print(f"  sum of plane 3 over rows 0, 4, 8: mean {cm:.1f} (reference {3*MEAN:.0f}) "
              f"sd {cs:.1f} (independent reference {math.sqrt(3*var):.1f})")


if __name__ == "__main__":
    main(sys.argv[1])
