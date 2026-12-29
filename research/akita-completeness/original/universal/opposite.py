from functools import cache
from itertools import product

from oneoutside import table
from outsidedefect import shape
from spanrun import data

assert __debug__


def block(j):
    return range(64 * (j % 4), 64 * (j % 4 + 1))


def defect(r):
    return r - 1 - (r >= 4)


for row in range(23, 29):
    for j in range(4):
        groups, seen = table(row, block(j), set())
        _, opposite = table(row, block(j ^ 2), set())
        assert not seen & opposite
        assert len(groups) <= 64
        for end in (1, 2):
            counts = [0] * 64
            for item in groups:
                counts[item[end]] += 1
            counts[0 if end == 1 else 63] = 0
            assert max(counts) <= 1
        for r in range(2, 9):
            for start in range(11):
                for k in range(1, 55):
                    m, n = shape(row, block(j)[start : start + k])
                    q = defect(r) + k
                    if m <= q or n + q - m < min(k, r + 1):
                        break
                if m <= q and n + q - m >= min(k, r + 1):
                    break
            assert m <= q and n + q - m >= min(k, r + 1)


@cache
def run(j, r, endpoints=False):
    a = 60 * j + 10 + 10 * endpoints + r
    return tuple(map(min, data[a], data[a + 30]))


@cache
def exterior(j, r, h):
    if j < 4:
        return 0 if r <= 1 else defect(r) + (j % 4 in (1, 2))
    if r <= 1:
        return min(0, 2 * r - min(d - run(j ^ 2, r)[d] for d in range(4 * h, 65)))
    bound = run(j ^ 2, r)
    loss = min(d - bound[d] for d in range(4 * h, 65))
    return min(defect(r) + (j % 4 in (1, 2)), defect(r) + r - loss)


@cache
def profiles(j, t, e, axis, h):
    bound = run(j, t - axis, e == 1 and not axis)
    out = []
    for r in range(t - axis + 1):
        z = exterior(j, r, h)
        k = max(
            (bound[d] for d in range(4 * h, 65) if d <= t + z + bound[d] + axis),
            default=-100,
        )
        if t + z + k >= 4 * h:
            out.append((z, k, r))
    return out


def possible(j, x, y, e, f, g):
    h = x + y - e
    for (z, k, r), (w, l, s) in product(
        profiles(j, x, e, f, h), profiles(j, y, e, g, h)
    ):
        if (
            min(r + e - x, s + e - y) <= 0
            and max(z, w) >= 1
            and min(x + z, y + w) + min(k, l) >= 4 * h
        ):
            return True
    return False


for x, y, e, f, g in product(range(1, 10), range(1, 10), range(3), range(2), range(2)):
    if (
        x + y - e > 16
        or x < e
        or y < e
        or (e == 2 and not f * g)
        or x - f > 8
        or y - g > 8
    ):
        continue
    for j in range(24):
        if j < 4:
            assert not possible(j, x, y, e, f, g)
        assert not (possible(j, x, y, e, f, g) and possible(j ^ 2, x, y, e, f, g))
assert 24 * 11 * 54 * 4 * 9 * 6 + 72 * 2 * 512 * 64 * 9 < 2**26
print("Every opposite pair supplies a comparison.")
