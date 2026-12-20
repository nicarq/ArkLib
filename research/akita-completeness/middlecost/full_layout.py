from fractions import Fraction as F

from layout import SEL, Q


def early(x, j):
    assert 60 <= x < 65
    k = (x - 60) * 256 + j
    options = [
        (r, (11 * r + 2) % 8)
        for r in range(max(0, (8 * k - 2) // 11), min(1024, (8 * k + 9) // 11 + 1))
        if (11 * r + 2) // 8 == k
    ]
    assert len(options) <= 1
    return options[0] if options else None


def late(x, j):
    assert 65 <= x < 109 and j >= 130
    y = 256 * x + j - 16768
    return y // 11 if y % 11 == 0 else None


def triangular(matrix):
    n = len(matrix)
    a = [list(row) for row in matrix]
    scale = 1
    pivot = []
    for j in range(len(a[0])):
        r = len(pivot)
        i = next((k for k in range(r, n) if a[k][j]), None)
        if i is None:
            continue
        a[i], a[r] = a[r], a[i]
        z = a[r][j]
        pivot.append(j)
        for k in range(r + 1, n):
            u = a[k][j]
            v = [e * z - d * u for e, d in zip(a[k], a[r])]
            assert all(t % scale == 0 for t in v)
            a[k] = [t // scale for t in v]
        scale = z
        if len(pivot) == n:
            break
    return pivot, scale


def sets(sig, verbose=False):
    for g in range(11):
        cols = [j for j in range(130, 256) if j % 11 == g]
        rows = []
        for x in range(60, 65):
            labels = [early(x, j) for j in cols]
            if labels[0] is None:
                assert all(t is None for t in labels)
                continue
            assert len({t[1] for t in labels}) == 1
            rows.append([sig[t[0]] for t in labels])
        d = len(rows)
        for x in range(65, 109):
            labels = [late(x, j) for j in cols]
            if labels[0] is None:
                assert all(t is None for t in labels)
                continue
            rows.append([sig[t] for t in labels])
        assert len(rows) == d + 4
        pivots, det = triangular(rows)
        if len(pivots) < len(rows) or det % Q == 0:
            return False
        if verbose:
            print(
                "residue, opening rows, pivot columns, absolute minor",
                g,
                d,
                [cols[p] for p in pivots],
                abs(det),
            )
    return True


def run():
    sig = [1 if ((i**3 + i) % 1031) < 516 else -1 for i in range(1024)]
    assert sets(sig, True)
    assert SEL * (88 * F(2 * ((Q + 7) // 8 + 2), Q) ** 256 + F(1, 2**128)) < F(
        1, 2**100
    )
    for j in range(512):
        channels = [(171 * (j - d)) % 512 + 512 * a for d in (0, 1, 2) for a in (0, 1)]
        words = set()
        for b in range(16, 29):
            for p in channels:
                x, t = divmod(1024 * b + p - 15808, 128)
                key = (x, 2 * (t // 16) + t % 2, (t // 2) % 8)
                assert key not in words and 0 <= x < 109
                words.add(key)
        assert len(words) == 78
    print("all 512 columns have 13 T1 blocks with 6 different digit positions")


if __name__ == "__main__":
    run()
