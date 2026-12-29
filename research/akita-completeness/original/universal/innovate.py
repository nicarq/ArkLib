from fractions import Fraction as F

assert __debug__
q = 2**32 - 99
assert q**1024 > 2**32767
assert 32 * F(5 * 8**9, q) ** 256 < F(1, 2**675)


def packet(row, i, c):
    t = 4 + 8 * (row - 16) + i
    x = t * 256 + c - 16768
    return None if x < 0 else x // 11


def window(row):
    left = 128 if row == 23 else 0
    j = next(
        c
        for c in range(left, left + 11)
        if (256 * (4 + 8 * (row - 16)) + c - 16768) % 11 == 2
    )
    for c in range(255):
        assert sum(packet(row, i, c) != packet(row, i, c + 1) for i in range(9)) <= 1
    for k in range(1, 28):
        a = [{packet(row, i, c) for c in range(j, j + k)} - {None} for i in range(9)]
        assert sum(map(len, a)) == len(set.union(*a))
        for i in range(9):
            if a[i] and k <= 5:
                x = 256 * (4 + 8 * (row - 16) + i) + j - 16768
                g = {t // 11 for t in range(8 * x, 8 * (x + k))}
                for z in range(x, x + k):
                    assert any(
                        t % 11 < 10 and (t // 11 ^ 4) not in g
                        for t in range(8 * z, 8 * z + 8)
                    )
        yield sum(map(len, a))


def check(h):
    gap = min(17, 5 + max(h, 1))
    for row in range(23, 29):
        counts = list(window(row))
        prior = 0
        for k, total in enumerate(counts, 1):
            if k == 1:
                assert total <= 9 and gap > 0
            elif k <= 5:
                rank = (gap + 1) // 2 + k - 1
                available = (4 if row == 23 else 9) - total + rank
                if rank > total:
                    break
                assert available >= min(k, h + 1)
            else:
                deficiency = 2 * prior - gap - 2 * (k - 1)
                assert 9 - deficiency - (total - prior) >= h + 1
            if 2 * total < gap + 2 * k:
                break
            prior = total
        else:
            raise AssertionError
    return gap


for h in range(17):
    gap = check(h)
    for t in range(h, min(18, h + 2, 2 * h) + 1):
        assert gap + t <= 8 * max(1, h)
    print(h, gap)


assert 6 * (27 * 256 * 2 + 27 * 4 + 211 * 11) < 2**17
assert 2**17 * 32 * F(5 * 8**9, q) ** 256 < F(1, 2**658)
assert 6 * 18 * 2**500 < 2**508
assert 6 * (18 * 2**2000 + 2**1500 + 2**1700) < 2**2010
for row in range(23, 29):
    lengths = {}
    for i in range(9):
        for c in range(256):
            g = packet(row, i, c)
            if g is not None:
                counts = lengths.setdefault(g, [0] * 9)
                counts[i] += 1
    singles = [g for g, z in lengths.items() if max(z) == 1]
    assert singles == ([802] if row == 28 else [])
