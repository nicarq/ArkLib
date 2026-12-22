from collections import defaultdict
from fractions import Fraction as Q
from math import ceil

from place_budget import exact_one, rows, slots, tighter

assert __debug__


def inspect(A, b, sole):
    entries = range(128 * b, 128 * b + 128) if sole < 0 else (sole,)
    z = defaultdict(dict)
    hits = set()
    for v in range(2560):
        for t, m in enumerate((4, 4, 4, 4, 1, 0) if sole >= 0 else (4,) * 6):
            r, c = divmod(v * 6 + t, 256)
            if r % 8 in A and m:
                z[c][r] = m * m
    for i in entries:
        for q in range(i * 11, (i + 1) * 11):
            r, c = divmod(15360 + q // 8, 256)
            if r % 8 in A:
                z[c][r] = 16
            r, c = divmod(16768 + q, 256)
            if r == 109 or r % 8 in A:
                z[c][r] = 16
                if sole >= 0:
                    hits.add(c)
    end = 50688 + 65536 + 8192 + 2 * 1408 + 2 * 4096 + 2 * 704
    assert ceil(Q(end, 2048)) == 67
    for c in range(128, 128 + ceil(Q(end, 2048))):
        z[c][109] = 16
    assert slots(A, b, sole) == [
        [sum(z[c].values()), len(z[c]), int(c in hits)] for c in range(256)
    ]


def budgets(A, b, sole):
    valid = rows(A, b, True)
    d = len({r % 4 for r in A})
    m = (0, 4, 6, 7, 8)[d]
    free = d <= 2 and not {3, 4} <= set(A)
    layout = slots(A, b, sole)
    before = [0] * 512
    mean = [0] * 512
    n = [0] * 512
    for c, (v, t, hit) in enumerate(layout):
        if not t:
            continue
        p0 = 4817 if hit else 7168
        p1 = min(4840, (224 * (31 * v + 53) + 255) // 256)
        p2 = (224 * 31 * v + 14399) // 14400
        for j in range(48):
            i = (48 * c + j) % 512
            before[i] += 224 * m * m if j >= 32 else 14336
            mean[i] += (p0, p1, p2)[j // 16]
    for r in valid | {109}:
        for j in range(32):
            i = (12288 + 32 * r + j) % 512
            before[i] += 14336
            mean[i] += 4817
        for j in range(128):
            i = (15808 + 128 * r + j) % 512
            early = (r, j) < (108, 64)
            before[i] += 8200 if early else 14336
            mean[i] += 4817 if early or free else 14336
            n[i] += int(early or free)
    for j in range(192, 840):
        i = (29696 + j) % 512
        t = 224 if 432 <= j < 752 or 768 <= j < 832 else 14336
        before[i] += t
        mean[i] += t
    for i in range(512):
        a = exact_one(A, b, sole, i)
        assert a == (before[i], mean[i], n[i]), (i, a, (before[i], mean[i], n[i]))
        z = tighter(A, b, True, i)
        assert all(x <= y for x, y in zip(a, z, strict=True))


def test():
    upper = []
    for j in range(6):
        q = []
        for z in range(-3264, 3265):
            for k in range(j):
                z = (z + 4) // 8
            q.append(abs((z + 4) % 8 - 4))
        upper.append(max(q))
    assert upper == [4, 4, 4, 4, 1, 0]
    print("six amplitude caps", upper)
    k = 0
    for n in (2, 34, 156, 255):
        A = tuple(i for i in range(8) if (1 << i) & n)
        for b in range(8):
            for sole in (-1, b * 128, b * 128 + 127):
                inspect(A, b, sole)
                budgets(A, b, sole)
                k += 1
    print("reconstructed layouts", k, "individual high positions", k * 512)


if __name__ == "__main__":
    test()
