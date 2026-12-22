from bisect import bisect_left
from functools import cache
from itertools import combinations
from random import Random

assert __debug__
tag = [(a, b) for a in range(5) for b in range(5 - a)]


@cache
def triples(n, j):
    faces = []
    for p, u, v in combinations(range(len(tag)), 3):
        x, y = tag[p]
        a, b = tag[u][0] - x, tag[u][1] - y
        c, d = tag[v][0] - x, tag[v][1] - y
        det = a * d - b * c
        if not det:
            continue
        i = (n - 32 * x) * d - (j - 32 * y) * c
        k = (j - 32 * y) * a - (n - 32 * x) * b
        if det < 0:
            det = -det
            i = -i
            k = -k
        t = 32 * det - i - k
        if min(t, i, k) < 0:
            continue
        assert sum(tag[r][0] * z for r, z in ((p, t), (u, i), (v, k))) == n * det
        assert sum(tag[r][1] * z for r, z in ((p, t), (u, i), (v, k))) == j * det
        faces.append((p, u, v, t, i, k, det))
    assert faces
    return faces


def test():
    rng = Random(153)
    checks = cases = 0
    with open("tagged.out") as f, open("packets.out") as g:
        for row, ans in zip(f, g, strict=True):
            a, b, *groups = map(int, row.split())
            x, y, *z = map(int, ans.split())
            assert a == x == 1 and b == y and len(z) == 8385
            end = 128 * max(a, b)
            grid = list(range(0, min(192, end), 4)) + list(range(192, end, 16)) + [end]
            assert len(groups) == 25 * len(grid)
            sample = rng.randrange(1, 129)
            for n, j in (
                (sample, rng.randrange(129 - sample)),
                (64, 32),
                (17, 43),
                (128, 0),
                (1, 0),
            ):
                T = n + b * j
                idx = bisect_left(grid, T)
                lo, hi = grid[idx - 1 : idx + 1]
                vals = []
                for m, l in tag:
                    r = (5 * m + l) * len(grid) + idx
                    value = -(
                        -((hi - T) * groups[r - 1] + (T - lo) * groups[r]) // (hi - lo)
                    )
                    vals.append((m + b * l) * value)
                value = z[sum(129 - t for t in range(n)) + j]
                exact = 0
                for p, u, v, e, f1, g1, d in triples(n, j):
                    r = vals[p] * e + vals[u] * f1 + vals[v] * g1
                    assert r <= value * d * T
                    exact = max(exact, -(-r // (d * T)))
                    checks += 1
                assert exact == value
                cases += 1
    print("upper planes and primal matches", cases, "feasible triples", checks)


if __name__ == "__main__":
    test()
