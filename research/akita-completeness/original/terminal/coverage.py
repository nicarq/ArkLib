from fractions import Fraction as F
from math import log

from phasegrid import price

from terminal import Q, explow

assert __debug__

logs = {
    168: (0, 0, 0, 21321, 16309, 12228, 9169, 7025, 5568, 4583, 3914, 3455, 3137, 2917),
    336: (
        0,
        0,
        0,
        20963,
        15712,
        11386,
        8149,
        5911,
        4411,
        3407,
        2729,
        2265,
        1945,
        1723,
        1567,
    ),
}


def cells(r, j):
    k = 1024 * r + 16 * j
    assert 15808 <= k < 29888
    return (k - 15808) // 128, (k - 15808) // 16 % 8


def checks():
    for phase in range(3):
        for left in [0, 1]:
            used = {}
            for r in range(16, 24):
                for j in range(phase, 64, 3):
                    if (j < 4 and left) or (j >= 60 and not left):
                        continue
                    t, l = cells(r, j)
                    assert 4 <= t <= 68
                    assert l not in used.setdefault(t, set())
                    assert (l + 4) % 8 not in used[t]
                    used[t].add(l)
    assert cells(23, 36) == (65, 0)
    assert cells(29, 11) == (109, 7)


def coverage(active, strong, split):
    z = []
    for j in range(64):
        low = sum((64 * r + j) % 3 == 0 for r in range(12) if strong or r != 6)
        raw = sum(
            cells(r, j)[0] in active or cells(r, j)[0] >= 65 for r in range(16, 24)
        )
        assert cells(23, j)[0] >= 65 if j >= 36 else cells(23, j)[0] < 65
        z.append(raw + low + int(j < 12))
    total = F(3132, 1000) + F(
        sum(
            logs[168 if split and (j < 4 or j >= 60) else 336][n]
            for j, n in enumerate(z)
        ),
        64000,
    )
    print(strong, split, {n: z.count(n) for n in sorted(set(z))}, float(total))


if __name__ == "__main__":
    checks()
    for strong in [False, True]:
        for ts in [range(4, 53), range(4, 60), range(4, 65)]:
            for split in [False, True]:
                coverage(ts, strong, split)
    for n in range(3, 14):
        for N in (168, 176, 336, 352):
            p = price(n, 40, N)
            b = F(logs[168 if N < 200 else 336][n], 1000)
            if not Q * p < explow(b):
                print(n, N, log(float(p)), float(b))
            assert Q * p < explow(b)
