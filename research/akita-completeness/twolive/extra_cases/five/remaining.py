import sys
from collections import Counter, defaultdict

I = 254
count = int.bit_count


def bits(mask):
    while mask:
        yield mask & -mask
        mask &= mask - 1


def required(row):
    noncol = I ^ row[9]
    marks = noncol & ~row[8]
    forced = 0
    for group in row[12:]:
        if group & marks:
            forced |= noncol ^ group
    assert not forced & ~row[7]
    return forced


profiles = defaultdict(list)
with open("../six.all") as f:
    for line in f:
        key, *data = line.split()
        if key != "case":
            continue
        a, m, b, k, p, M, E = map(int, data)
        if a == 5:
            continue
        assert a in (3, 4)
        profiles[m, b, k, p].append((a, M, E, None))
with open("classify.data") as f:
    rows = [list(map(int, line.split())) for line in f]
for row in rows:
    m, b, k, p, M, _, _, E, L, C, z, P, *groups = row
    if E != z:
        profiles[m, b, k, p].append((5, M, E, row))


def residual(row):
    m, b, k, p, _, _, _, E, L, C, z, _, *groups = row
    if E == z:
        return
    H = C & ~L
    F0 = required(row)
    assert F0
    assert (not m and not H) or count(H) == 2 + m
    for more in bits(E ^ z) if F0 == z else [0]:
        F = F0 | more
        inactive = F & L & ~z
        for target in bits(H) if m else [H]:
            U = target
            if target:
                for group in groups:
                    if group & F:
                        circuit = I ^ C ^ group
                        if count(circuit) > 2:
                            U = -1
                            break
                        U |= circuit
            if U < 0 or U & inactive:
                continue
            for a, M, accepted, other in profiles[m, b, k, p]:
                if F & ~accepted or M & inactive or U & M and U & ~M:
                    continue
                if a > 7 - count(inactive) - max(0, count(U) - 1):
                    continue
                if other is not None:
                    if other[8] != L or required(other) & ~E:
                        continue
                    if inactive & ~other[10] or U & other[10]:
                        continue
                    if count(U) > 1 and U & ~other[11]:
                        continue
                yield a, M, F, target, U, inactive


counts = Counter()
for row in rows:
    for item in sorted(set(residual(row))):
        a, M, F, target, U, inactive = item
        m, b, k, p, D, options, idx, E, L, C, z, P, *groups = row
        if m:
            assert a == 4 and count(U) == 4 and not inactive and count(target) == 1
        else:
            assert a in (3, 4) and not target and not U and count(inactive) == 2
            assert L == inactive == F == P and not z and not C
            assert not M & L and not D & L
        key = (
            m,
            tuple(sorted(map(count, groups))),
            count(L),
            count(C & ~L),
            count(P & ~L),
            a,
            count(U),
            count(inactive),
        )
        counts[key] += 1
        print(*row[:12], *item)
for key, n in sorted(counts.items()):
    print(key, n, file=sys.stderr)
