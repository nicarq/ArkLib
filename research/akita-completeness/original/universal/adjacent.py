from functools import cache
from itertools import product

import oneoutside
import spanrun
from opposite import block, defect

assert __debug__


def scans(row, b, c):
    remaining = [i for i in range(4) if i not in (b, c)]
    if remaining == [0, 3]:
        base, seen = oneoutside.table(row, block(3), set())
        last, extra = oneoutside.table(row, block(0), seen)
        assert sum(a == 0 for _, a, z in last) <= 2
        assert all(sum(a == v for _, a, z in last) <= 1 for v in range(1, 64))
        seen |= extra
        initial = list(block(3))
    else:
        assert remaining[1] == remaining[0] + 1
        initial = [u for i in remaining for u in block(i)]
        base, seen = oneoutside.table(row, initial, set())
    offset = next(c for c in range(11) if not any(a == c + 1 for i, a, z in base))
    tail = initial[offset:]
    groups, _ = oneoutside.table(row, tail, set())
    assert oneoutside.shape(groups, len(tail)) == [{i for i, a, z in groups if a == 0}]
    assert all(sum(a == v for _, a, z in base) <= 1 for v in range(1, len(initial)))
    assert all(sum(z == v for _, a, z in base) <= 1 for v in range(len(initial) - 1))
    for direction in (1, -1):
        groups, _ = oneoutside.table(row, block(c)[::direction], seen)
        if sum(a == 0 for _, a, z in groups) > 2:
            continue
        starts, stops = [0] * 64, [0] * 9
        for i, a, z in groups:
            assert z == min(63, a + 10) or a == 0
            assert not starts[a] & (1 << i)
            starts[a] |= 1 << i
            if not a:
                stops[i] = z
        assert max(x.bit_count() for x in starts[1:]) <= 1
        yield starts + stops


def tables():
    keys = [(j, c) for j in range(24) for c in range(4) if (j - c) % 2]
    commands = {key: list(scans(23 + key[0] // 4, key[0] % 4, key[1])) for key in keys}
    assert all(commands.values())
    inputs = [v for batch in commands.values() for v in batch]
    inputs += [
        spanrun.geometry(23 + j // 4, j % 4, d) for j in range(24) for d in range(2)
    ]
    data = spanrun.run_tables(inputs, 14)
    hs = data[-48 * 31 + 30 :: 31]
    for j in range(24):
        if j == 20:
            continue
        for i in range(127):
            if min(hs[2 * j][i], hs[2 * j + 1][i]) >= 10:
                assert 2 * (i + 1) == 16
    it = iter(data)
    return {key: [[next(it) for _ in range(31)] for _ in commands[key]] for key in keys}


p = tables()


@cache
def cut(j, c, r, h):
    loss = min(d - min(a[10 + r][d] for a in p[j, c]) for d in range(4 * h, 65))
    w = 0 if r <= 1 else defect(r)
    wrap = {j % 4, c} == {1, 2}
    return min(w + (j % 4 in [1, 2] and r >= 2), w + wrap - loss)


@cache
def profiles(j, c, t, e, f, h):
    a = 60 * j + 10 + 10 * (e == 1 and not f) + t - f
    src = list(map(min, spanrun.data[a], spanrun.data[a + 30]))
    for_values = []
    for r in range(t - f + 1):
        z = cut(j, c, r, h)
        k = max(
            [v for d, v in enumerate(src) if d >= 4 * h and d <= t + z + v + f],
            default=-100,
        )
        if k + t + z >= 4 * h:
            for_values.append((r, z, k))
    return for_values


def gaps(j, c, x, y, e, f, g):
    h = x + y - e
    for (r, z, k), (s, w, l) in product(
        profiles(j, c, x, e, f, h), profiles(j, c, y, e, g, h)
    ):
        if min(r + e - x, s + e - y) > 0 or max(z, w) < 1:
            continue
        if min(x + z, y + w) + min(k, l) >= 4 * h:
            yield z, w, min(k, l)


for args in product(range(1, 10), range(1, 10), range(3), range(2), range(2)):
    x, y, e, f, g = args
    if (
        min(x, y) < e
        or x + y - e > 16
        or (e == 2 and not f * g)
        or x - f > 8
        or y - g > 8
    ):
        continue
    for j, c in p:
        other = 4 * (j // 4) + c
        if j > other:
            continue
        for left, right in product(gaps(j, c, *args), gaps(other, j % 4, *args)):
            assert args == (2, 2, 1, 0, 0)
            assert any(
                i != 20
                and min(z, w) <= 0
                and k >= 10
                and 2 + k + max(z, w) <= 14
                and 2 + k + min(z, w) <= 13
                for i, (z, w, k) in ((j, left), (other, right))
            )
assert 96 * 2 * 512 * 64 * 9 + 48 * 11 * 54 * 4 * 9 * 6 + 48 * 128 * 10 * 2 * 9 < 2**26
print("At most one low band per row remains.")
