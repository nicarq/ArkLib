from fractions import Fraction
from math import comb

from grouped import tile
from suffix import window

assert __debug__

GROUPS = (
    (2, 3, 11, 12, 13, 14, 15, 20),
    (8, 9, 31, 44, 46, 47, 48, 49),
    (6, 7, 34, 35, 36, 37, 38, 39),
    (1, 16, 17, 18, 19, 21, 22, 28),
    (0, 4, 5, 45, 50, 51, 52, 53),
    (10, 24, 25, 27, 60, 61, 62, 63),
    (26, 30, 32, 33, 40, 41, 42, 43),
    (23, 29, 54, 55, 56, 57, 58, 59),
)
PRELIM = 4 * 511 + 255
SUFFIX = ((192, 224), (416, 432), (688, 752), (760, 768), (800, 832), (836, 840))


def products(group):
    return {(r, b) for r in range(30) for b in range(4) if tile(r, b) in group}


def free_rows(E):
    return set(range(24, 29)) - {r for r, b in E}


def raw_window(E, i):
    A = window(i) | set(range(16, 32))
    a = (256 * i - 16768) * 8

    def words(c):
        return {(a + 8 * c + l) // 11 for l in range(8)}

    strip = {(64 * r + j) // 3 for r, b in E if r < 12 for j in range(64)}
    seen = {s for c in strip for s in words(c)}
    A = {c for c in A if not words(c) & seen}
    for r, b in E:
        if r < 12:
            A -= {64 * b + j for j in range(64) if 129 <= (64 * r + j) // 3 < 141}
        if r in (14, 15):
            A -= {64 * b + j for j in range(64) if (64 * (r - 12) + j) // 2 in (i, 109)}
        if r == 29:
            A -= {64 * b + k // 16 for h, v in SUFFIX for k in range(h, v)}
    assert all(a <= 11 * s and 11 * (s + 1) <= a + 2048 for c in A for s in words(c))
    assert max(sum((a + 8 * c + l) % 11 == 10 for c in A) for l in range(8)) <= 22
    return A


def slice_window(E, s):
    start, stop = 110 * s // 4, 110 * (s + 1) // 4
    J = set(range(80 if s == 2 else 16, 216))
    assert J <= set(range(8 * (65 - start), 8 * (min(109, stop) - start)))
    assert (15808 % 16, 15808 // 16) == (0, 988)
    links = {}
    for w in J:
        h = 15808 + 16 * (8 * start + w)
        row, j = divmod(h, 1024)
        assert j % 16 == 0 and h + 15 < 29888
        links[w] = {64 * b + j // 16 for r, b in E if r == row}
    W = {w for w in J if not links[w]}
    if s == 2 and len(W) < 86:
        bands = {b for r, b in E if r == 24}
        assert bands and (bands <= {0, 1} or bands <= {2, 3})
        W.update(108 + i for i in (range(14) if max(bands) < 2 else range(24, 38)))
    D = {j for w in W for j in links[w]}
    assert len(W) >= 86 and not D & W and W <= J
    return W, D


def rank(p, a, x):
    h = (a - PRELIM) // 2
    loss = a * x // 128 if x < 64 else (a - h) * x // 128 + h if x < 128 else a
    return p * x - loss


def margin(p, a, x, m):
    r = rank(p, a, x) - m
    return max(2 * r, (8 * r - 44 * x) // 3) - 32 * (2 * x - 1)


def reduced(p, a, m):
    return 2 * (p * 1024 - a - m) - 32 * 1024


def test(p, a, m, t, anchor=None):
    v = reduced(p, a, m)
    if t > 2047:
        return v
    for x in range(t, 2049):
        direct = margin(p, a, x, m)
        if x < 1024:
            mismatch = 2 * (p * (1024 - x) - a - m) - 32 * (1024 + 2 * x - 1)
            matched = margin((p if anchor is None else anchor) + 42, a, x, m)
            direct = max(direct, min(mismatch, matched))
        v = min(v, direct)
    return v


def check():
    assert sorted(t for group in GROUPS for t in group) == list(range(64))
    assert sum(1 for h, v in SUFFIX for _ in range(h, v)) == 32 + 16 + 64 + 8 + 32 + 4
    assert (
        29888 - 29 * 1024 == 192
        and 15808 + 66 * 128 <= 24 * 1024 < 29 * 1024 <= 15808 + 109 * 128
    )
    miss = Fraction(comb(8, 2) * comb(38, 31), 2**98)
    one = 0
    for group in GROUPS:
        E = products(group)
        assert len(free_rows(E)) >= 4
        a = PRELIM + 128 * len(E)
        windows = [raw_window(E, i) for i in range(66, 109)]
        p = min(map(len, windows)) - 109
        assert reduced(p, a, 0) > 16000
        anchor = max(map(len, windows)) - 109
        assert test(p, a, 0, 2, anchor) >= 235
        assert 2 * (p * 1023 - a) - 32 * 1025 > 16000
        r = rank(anchor + 42, a, 1)
        one += 4 * (
            2**32 * Fraction(33, 256) ** r
            + miss * Fraction(1, 2 ** margin(anchor + 42, a, 1, 0))
        )
        out = []
        for s in (2, 3):
            W, D = slice_window(E, s)
            v = min(len(A - D) for A in windows) - 109
            res = []
            for l in range(1, 257):
                need = 32 * l + 64
                m = min(rank(8 * (len(W) - 67), a, l), 2047 + need)
                t = (m - need) // 2 + 1 if m < 2047 + need else 2048
                assert t > 1
                res.append(test(v, a, m, t) - 32 * (l + 1))
            assert min(res) > 580
            out.append((len(W), v, min(res)))
        print(group, len(E), p, anchor, r, *out)
    assert one < Fraction(1, 2**166)
    terms = 8 * 2048 * 43 * 16
    two = Fraction(terms, 2**235)
    sketch = Fraction(2 * 256 * 2 * terms, 2**580)
    late = Fraction(8 * 256 * 16, 2**256)
    assert 2 * (Fraction(1, 2**181) + 3 * (one + two + sketch + late)) < Fraction(
        1, 2**162
    )
    print("Eight separate comparisons, combined price < 2^-162")


if __name__ == "__main__":
    check()
