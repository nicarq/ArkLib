from collections import Counter
from itertools import product

import check
import seven_check as sv

for block in range(23, 29):
    base = (block * 8 - 124) * 256
    direct = []
    for a in range(1024):
        group = {}
        for t in range(16768 + 11 * a, 16779 + 11 * a):
            row, col = divmod(t - base, 256)
            if 0 <= row < 9:
                group.setdefault(row, set()).add(col)
        if group:
            direct.append(group)
    assert tuple(direct) == check.source(block)
    for mask in range(512):
        rows = [j for j in range(9) if mask >> j & 1]
        for b in range(4):
            assert check.columns(rows, b) == {
                64 * b + k for k in range(64) if (4 + k) // 8 in rows
            }
print("direct geometry OK")


def ranks(n, e, fixed, split):
    N = n - e
    m = (0, 10, 17)[e]
    size = e * 4 if fixed else 4 * (2 * n - e)
    for f, g, u, v in product(
        range(1 if fixed else N + 1),
        range(1 if fixed else N + 1),
        range(e + 1),
        range(e + 1),
    ):
        d = f + g + max(u, v)
        if (f, u) > (g, v) or d == 0 or d >= 2 * n - e or (not fixed and not f + g):
            continue
        a0 = 4 * d - f - u
        b0 = 4 * d - g - v
        for a in [a0] if split else range(a0 + b0 + 1):
            b = a0 + b0 - a
            if a + f + u > size or b + g + v > size:
                continue

            def c(z, t, i, j):
                return (
                    m
                    + (i + j) * (z + size - t)
                    + (N - i) * (z + i)
                    + (e - j) * (z + i + j)
                )

            for x in range(max(a, 1), 212):
                top = min(211, 3 * c(x, a, f, u) // 16 - x)
                bottom = max(
                    b, 1, (16 * x - 3 * c(0, b, g, v) + 3 * n - 17) // (3 * n - 16)
                )
                if bottom > top:
                    continue
                for y in range(bottom, top + 1):
                    assert 16 * (x + y) <= 3 * min(c(x, a, f, u), c(y, b, g, v))
                    o = min(x - a, y - b)
                    H = size + o
                    I = min(x if not f else H, y if not g else H)
                    J = min(x + f if not u else H, y + g if not v else H)
                    if split or not fixed:
                        options = []
                        for A, B in product(range(4 * e + 1), repeat=2):
                            if (
                                A + B != 8 * max(u, v) - u - v
                                or A + u > 4 * e
                                or B + v > 4 * e
                            ):
                                continue
                            if A > x + f or B > y + g:
                                continue
                            if split and A + u != 4 * max(u, v):
                                continue
                            options.append(min(x + f + 4 * e - A, y + g + 4 * e - B))
                        if not options:
                            continue
                        J = min(J, max(options))
                    if split:

                        def code(z, i, j, I=I, J=J):
                            return (
                                m
                                + i * I
                                + (N - i) * min(I, z + i)
                                + j * J
                                + (e - j) * min(J, z + i + j)
                            )

                        if 16 * (x + y) > 3 * min(code(x, f, u), code(y, g, v)):
                            continue
                    yield (x + y, f, u, g, v, x, y, o, H, I, J)


for n in range(6, 10):
    for e in range(3):
        for fixed, split in [(True, False), (False, False), (False, True)]:
            if n - e > 7 or fixed and e == 0 or not fixed and n != 6 + split:
                continue
            ref = Counter(ranks(n, e, fixed, split))
            actual = Counter(
                v
                for v in (sv.strong(n, e) if split else check.all_ranks(n, e, fixed))
                if max(v[5:7]) <= 211
            )
            assert ref == actual, (
                n,
                e,
                fixed,
                split,
                (ref - actual).most_common(1),
                (actual - ref).most_common(1),
            )
            print(n, e, fixed, split, sum(ref.values()))
print("ranks OK")
