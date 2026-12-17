from collections import Counter
from math import gcd
from examples import COLS, build, rank, band, t_support


def component_rows(columns, rows):
    assert len(columns) == len(set(columns))
    assert all(0 <= k < 2560 for k in columns)
    assert len(rows) == 1024 and all(len(r) == len(columns) for r in rows)
    assert all(-64 <= x <= 63 for row in rows for x in row)
    active = {k for k, col in zip(columns, zip(*rows), strict=True) if any(col)}
    return active, [[tuple(rows[128*b+s]) for b in range(8)] for s in range(128)]


def basis(vectors):
    result = []
    for v in vectors:
        if rank(result+[v]) > len(result):
            result.append(v)
    return result


def signal(entries):
    return basis(list(zip(*entries)))


def two_values(entries):
    kinds = list(dict.fromkeys(v for v in entries if any(v)))
    if len(kinds) != 2:
        return None
    for x, y in (kinds, kinds[::-1]):
        i = next(i for i, v in enumerate(x) if v)
        g = gcd(x[i], y[i])
        a, b = y[i]//g, x[i]//g
        if abs(a) > abs(b) and all(a*u == b*v for u, v in zip(x, y, strict=True)):
            return abs(a), tuple(int(row == y) for row in entries)
    return None


def closure(active, bands, use_carries):
    clean = [s for s in range(59, 128) if active.isdisjoint(range(11*s, 11*s+11))]
    W, steps = [], []
    while len(W) < 8:
        old = len(W)
        for s in clean:
            updated = basis(W+signal(bands[s]))
            if 1 <= len(updated)-len(W) <= 3:
                steps.append(("raw", s, len(updated)-len(W)))
                W = updated
            if len(W) == 8:
                break
        if use_carries:
            for s in clean:
                pair = two_values(bands[s])
                if pair is None:
                    continue
                assert len(basis(W+signal(bands[s]))) == len(W)
                scale, w = pair
                updated = basis(W+[w])
                if len(updated) > len(W):
                    steps.append(("carry", s, scale))
                    W = updated
                if len(W) == 8:
                    break
        if old == len(W):
            break
    assert len(steps) <= len(W)
    return W, steps


def check(columns, rows, k, use_carries=True):
    active, bands = component_rows(columns, rows)
    r = 6*k//256
    assert k in active and (6*k+5)//256 == r < 4
    W, steps = closure(active, bands, use_carries)
    occupied = active | set.union(*(t_support(j) for j in active))

    def direct(j):
        entries = bands[j//11]
        labels = set(e for e in entries if any(e))
        indicators = [tuple(int(e == label) for e in entries) for label in labels]
        return j >= 32 and j not in occupied and rank(W+indicators) == len(W)

    def admissible(t, boundary=False):
        groups = {piece//8 for piece in range(11*t, 11*t+11)}
        return ((boundary or min(groups) >= 32) and groups.isdisjoint(occupied)
                and rank(W+signal(bands[t//8])) == len(W))

    methods = []
    for a in range(10):
        strip = band(a, r)
        if any(direct(j) for j in strip):
            methods.append("direct")
            continue
        start = 8*min(strip)
        allowed = range((start+10)//11, (start+64)//11)
        if sum(admissible(t) for t in allowed) >= 3:
            methods.append("mixed")
        elif (a == r == 0 and all(admissible(t, True) for t in range(21, 27))
              and not any(6*j < 512 and 6*j+5 >= 256 for j in active)):
            methods.append("boundary")
        else:
            methods.append("open")
    return len(W), steps, Counter(methods)


def controls():
    for case, enabled in (("mixed", True), ("carry", False), ("carry", True)):
        dim, steps, methods = check(COLS, build(case), 38, enabled)
        print(case, "carry enabled", enabled, "span", dim, "steps", len(steps), dict(methods))
        if case == "mixed":
            assert dim == 7 and methods == {"boundary": 1, "mixed": 9}
        elif enabled:
            assert dim == 8 and methods == {"direct": 10}
            assert steps[-1][0] == "carry" and steps[-1][-1] == 8
        else:
            assert dim == 7 and methods == {"open": 10}
    for a, b in [(2, 1), (-2, 1), (3, 2), (-3, 2), (-64, 63), (-1, 1)]:
        rows = build("carry")
        for s in range(59, 128):
            for j in range(8):
                rows[128*j+s][0] = a if j == (s-59)%7 else b
        dim, steps, methods = check(COLS, rows, 38)
        if abs(a) > 1:
            assert dim == 8 and methods == {"direct": 10}
            assert steps[-1] == ("carry", 59, abs(a))
        else:
            assert dim == 7 and methods == {"open": 10}
        print("ratio", str(a)+"/"+str(b), "span", dim, dict(methods))
    for n in [1, 2, 3]:
        rows = build("mixed")
        for s in range(59, 128):
            for b in range(8):
                rows[128*b+s] = [int(j < n and b == (s*n+j)%8) for j in range(7)]
        dim, steps, methods = check(COLS, rows, 38)
        assert dim == 8 and len(steps) == (8+n-1)//n and methods == {"direct": 10}
        print("later rank", n, "linear steps", len(steps), "all ten direct")
    rows = build("mixed")
    for s in range(59, 128):
        for b in range(8):
            rows[128*b+s] = [1]+[0]*6
    dim, _, methods = check(COLS, rows, 38)
    assert dim == 1 and methods == {"open": 10}
    print("constant later rows, uncovered signal, all ten stay open")


if __name__ == "__main__":
    controls()
