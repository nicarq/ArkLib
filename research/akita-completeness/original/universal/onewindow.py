import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "rank"))
from beforef import J as seeds
from beforef import checks
from beyond import Bits, Hs, Late
from prefix import clean, grille, last, low, near, raw

assert __debug__


early = [
    ((23, 24), (0,), 3, [820, 821, 822, 823, 826, 827, 847]),
    ((25, 26, 27, 28), (0,), 7, [752, 753, 757, 766, 767, 816, 817, 818, 819, 870]),
    ((28, 29), (1, 2, 3), 5, [16, 17, 18, 19, 48, 49, 51, 188, 189]),
    ((23, 24), (1, 2, 3), 5, [678, 680, 849, 851, 854, 857, 872, 892, 1021]),
    ((25,), (1, 2, 3), 4, [345, 360, 858, 861, 882, 883]),
    ((26, 27), (1, 2, 3), 5, [55, 337, 342, 346, 349, 505, 556, 557, 558]),
]
aligned = [
    ((60, 26, 26), (61, 26, 24), (62, 25, 25)),
    ((63, 26, 26), (64, 27, 26), (65, 25, 25)),
    ((66, 26, 26), (67, 27, 26), (68, 25, 25)),
    ((69, 26, 26), (70, 27, 26), (71, 25, 25)),
    ((72, 26, 26), (73, 27, 26), (74, 25, 25)),
    ((75, 26, 26), (76, 27, 26), (77, 25, 25)),
    ((111, 26, 26), (112, 26, 25), (113, 24, 25)),
    ((324, 26, 24), (325, 26, 25), (326, 26, 25)),
    ((495, 26, 24), (496, 27, 26), (497, 24, 25)),
    ((501, 26, 24), (502, 27, 26), (506, 24, 25)),
]
middle3 = [352, 353, 356, 359, 362, 363, 364, 365, 366, 367, 368, 369, 373, 379]
last3 = [42, 52, 53, 54, 56, 57, 78, 79]
outer2 = [608, 892, 1122, 1847, 1848, 1849]
z23 = [0, 2, 4, 22, 24, 26, 44, 46, 150, 152, 154, 252]
z456 = [6, 8, 28, 30, 32, 34, 138, 140, 146, 148, 158, 162, 164]
delayed = [47, 192, 194, 195, 196, 327, 328, 450]
binary = [1, 3, 5, 23, 25, 27, 101, 105, 122, 130, 151]
a456 = [
    (80, 5, 6, 6),
    (82, 6, 6, 6),
    (84, 6, 6, 6),
    (86, 6, 6, 6),
    (88, 6, 6, 5),
    (90, 6, 6, 6),
    (92, 6, 5, 6),
    (94, 5, 6, 6),
    (98, 6, 6, 6),
    (118, 6, 6, 5),
]
a7 = [
    (6, 6, 6, 6),
    (12, 6, 6, 6),
    (16, 6, 6, 6),
    (20, 6, 6, 6),
    (28, 6, 6, 6),
    (32, 6, 6, 5),
    (36, 6, 5, 6),
    (40, 6, 6, 6),
]
raw4 = [128, 129, 131, 141, 149, 153, 155, 157, 161, 165, 169]
outer31 = [561, 563, 567, 570, 595]
outer32 = [55, 179, 181, 437, 549]
b4567 = [(8, 6), (10, 4), (14, 4), (18, 4), (30, 4), (34, 4), (38, 4)]
y4567 = [114, 115, 116, 119, 120, 121]
w46 = [81, 87, 89, 91, 93, 95, 99]
w57 = [7, 9, 15, 17, 19, 35, 39]


def copies(width, bands, indices):
    return {width * b + j for b in bands for j in indices}


def t3(indices):
    return copies(512, range(1, 8), indices)


def t4(indices):
    return copies(256, range(2, 7), indices)


def t5(indices):
    return copies(128, range(4, 8), indices)


class Pool:
    def __init__(self, cells):
        self.free = set(cells)
        self.reserved = set()


def use(pool, active, protected=()):
    fixed = set(protected) - set(range(512))
    assert active and active <= pool.free and fixed <= pool.free
    assert not active & fixed, active & fixed
    pool.free.difference_update(active)
    pool.reserved.update(active | fixed)


def contractions(m, r, n, k, bits, tops=0):
    d = [128 * m * j for j in range(r + 1)]
    assert tops <= k and n > k
    for _ in range(k):
        for j in range(1, r + 1):
            d[j] = (d[j] + d[j - 1]) // 2
    margin = (n - k - int(bits == 128)) * bits - 32 * d[-1]
    assert margin >= 220, (m, r, n, k, bits, d[-1], margin)
    return margin


def paired(r, j):
    p = 1024 * r + j - 15808
    assert 65 * 128 <= p < 110 * 128
    a = p - 128 * (55 if p < 82 * 128 else 82)
    return {a, a ^ 1}


def first(pool, late=Late, bits=Bits, derived=range(752, 848), steps=early):
    assert len(late) == 160 and all(i ^ 1 in late and 1280 <= i < 3456 for i in late)
    assert all(65 * 128 <= i + 128 * r < 110 * 128 for i in late for r in (55, 82))
    use(pool, late)
    assert len(bits) == 11 and all(512 <= i < 688 and i % 8 >= 4 for i in bits)
    use(pool, bits, derived)
    contractions(1, 1, len(bits), 7, 128)
    paid = {r: set() for r in range(23, 30)}
    paid[29].add(0)
    for rows, bands, k, J in steps:
        assert len(set(J)) == len(J) and all(0 <= j < 1024 for j in J)
        protect = set()
        for r in rows:
            assert paid[r].isdisjoint(bands)
            protect |= copies(1024, paid[r], J)
            for j in J:
                protect |= paired(r, j)
            paid[r].update(bands)
        use(pool, copies(1024, bands, J), protect)
        contractions(len(bands), len(rows), len(J), k, 512)
    assert all(b == set(range(4)) for b in paid.values())


def triples(pool, groups=aligned):
    J = []
    inputs = set()
    protect = set()
    for group in groups:
        assert [j % 3 for j, _, _ in group] == [0, 1, 2]
        for j, r, s in group:
            assert 0 <= j < 510
            J.append(j)
            for b, t in zip((j % 3, 3 + j % 3), (r, s), strict=True):
                c = (512 * b + j) // 3
                assert 3 * c == 512 * b + j and c not in inputs and 24 <= t <= 28
                inputs.add(c)
                protect |= paired(t, c) | copies(1024, range(4), [c])
    assert J == sorted(set(J)) and len(J) == 30
    high = t3({j + a for j in J for a in (1, 2)})
    assert high <= pool.free
    use(pool, t3(J), protect | (high - t3(J)))
    assert (16**128) // (2**48) == 2**464
    for h in (1, 2, 3):
        contractions(7 * h, 2, len(groups), 8, 464 * h)


def fresh(i):
    assert 0 <= i < 2400 and i // 80 in {*range(12), 14, 15, 20, *range(23, 30)}


def second(pool):
    for rows, J in [([6, 8, 9, 10], middle3), ([11], last3)]:
        assert len(set(J)) == len(J)
        for r in rows:
            for j in J:
                assert 0 <= j < 512
                fresh(512 * r + j - 3312)
        use(pool, t3(J))
        contractions(7, len(rows), len(J), 11 if len(rows) == 4 else 4, 512)
    for i in outer2:
        fresh(i)
    use(pool, set(outer2), t3([(3312 + i) % 512 for i in outer2]))
    contractions(1, 1, len(set(outer2)), 4, 512)
    previous = set()
    for bands, J in [([2, 3], z23), ([4, 5, 6], z456)]:
        assert all(0 <= j < 256 and j % 2 == 0 for j in J) and len(set(J)) == len(J)
        affected = {272 + 128 * r + j // 2 for r in range(4) for j in J}
        for i in affected:
            fresh(i)
        H = (
            affected
            | copies(256, bands, [j + 1 for j in J])
            | copies(256, previous, [j + a for j in J for a in (0, 1)])
        )
        use(pool, copies(256, bands, J), H)
        previous.update(bands)
        contractions(len(bands), 4, len(J), 8, 512)
    assert previous == set(range(2, 7))
    assert len(delayed) == len(set(delayed))
    for c in delayed:
        assert 0 <= c < 512
        fresh(272 + c)
    use(
        pool,
        t3(delayed),
        {272 + c for c in delayed}
        | t4([2 * c % 256 + a for c in delayed for a in (0, 1)]),
    )
    contractions(7, 1, len(delayed), 4, 512)
    assert len(binary) == len(set(binary)) and all(0 <= j < 180 for j in binary)
    use(pool, t4(binary))
    contractions(5, 1, len(binary), 7, 128)


def response(pool, bands, rows, choices, k, previous=(), imposed=False):
    J = set()
    protect = set()
    for j, *suppliers in choices:
        assert j not in J and 0 <= j < 128 and j % 2 == 0
        J.add(j)
        for r, s in zip(rows, suppliers, strict=True):
            c = 64 * r + j // 2
            i = 256 * s + c - 1108
            assert 4 <= s <= 6 and 0 <= i < 672 and i % 7 != 6
            if imposed:
                protect |= t4([c]) | {i, i + 672}
    protect |= copies(128, bands, [j + 1 for j in J]) | copies(
        128, previous, [j + a for j in J for a in (0, 1)]
    )
    use(pool, copies(128, bands, J), protect)
    contractions(len(bands), len(rows), len(J), k, 598)


def raw_indices(J, rows, width, base, length, planes):
    assert len(J) == len(set(J)) and all(0 <= j < width for j in J)
    tops = 0
    for j in J:
        indices = [width * r + j - base for r in rows]
        assert all(0 <= i < length for i in indices)
        tops += any(i % planes == planes - 1 for i in indices)
    return tops


def third(pool, steps=(a456, a7, raw4, outer31, outer32, b4567, y4567, w46, w57)):
    a456, a7, raw4, outer31, outer32, b4567, y4567, w46, w57 = steps
    response(pool, [4, 5, 6], [0, 1, 3], a456, 8)
    response(pool, [7], [0, 1, 3], a7, 5, [4, 5, 6])
    touched = {2 * c % 128 + e for c in raw4 if c // 64 != 2 for e in (0, 1)}
    use(pool, t4(raw4), t5(touched))
    tops = raw_indices(raw4, [4, 5, 6], 256, 1108, 672, 7)
    contractions(5, 3, len(raw4), 8, 598, tops)
    for shift, I in ((0, outer31), (672, outer32)):
        assert len(I) == len(set(I)) and all(0 <= i < 672 for i in I)
        affected = {(1108 + i) % 256 for i in I}
        protect = t4(affected) | t5(
            [2 * c % 128 + a for c in affected if c // 64 != 2 for a in (0, 1)]
        )
        if shift:
            protect.update(I)
        use(pool, {shift + i for i in I}, protect)
        contractions(1, 1, len(I), 2, 598, sum(i % 7 == 6 for i in I))
    response(pool, [4, 5, 6, 7], [2], b4567, 3, imposed=True)
    for rows, bands, J, k, prev in [
        ([4], [4, 5, 6, 7], y4567, 4, []),
        ([5, 6], [4, 6], w46, 5, []),
        ([5, 6], [5, 7], w57, 5, [4, 6]),
    ]:
        tops = raw_indices(J, rows, 128, 560, 336, 6)
        use(pool, copies(128, bands, J), copies(128, prev, J))
        contractions(len(bands), len(rows), len(J), k, 726, tops)


def high_positions(C):
    H = set(range(16, 256)) - C
    assert len(H) >= 208
    m = len(H & set(range(176, 216)))
    assert m >= 24 and 4 * (m * 64 - 255) - 4096 >= 1028
    for r in range(6):
        J = [
            256 + j
            for j in H
            if (512 * r + 256 + j) % 3 == 0 and j < 254 and j not in range(176, 184)
        ]
        assert len(J) >= 65 and 320 * len(J) - 11 * (255 + 128 + 5 * 128) - 4096 >= 256
        for j in J:
            paired(24, (512 * r + j) // 3)
    return H


def high_window(C):
    H = high_positions(C)
    for r, donor in zip(range(6, 11), [1, 8, 15, 20, 27], strict=True):
        offsets = {j for j in H if (512 * r + 256 + j - 3312) // 80 == donor}
        assert len(offsets) >= 48
        for j in offsets:
            fresh(512 * r + 256 + j - 3312)
        grille(len(offsets), r + 1, 255, 4)
    for r in range(4):
        low(len(clean(H, 256, r, 1)), 12 + r, 255, 512, 10)
    for r in (4, 5, 6):
        raw(H, 256, r, 1108, 672, 7, 12 + r, 255)
    grille(len(H & set(range(180))), 19, 255, 1)


def inside(window=high_window):
    near()
    last()
    window(set())
    for i, r in enumerate([1, 0, 2, 3]):
        J = clean(range(64, 128), 128, r, 0)
        C = {64 * r + j // 2 for j in J}
        window(C)
        if r <= 1:
            low(len(J), 1 + i, 4, 640, 12)
        else:
            low(len(J), 12 + i, 255, 640, 12)


def charges():
    p = lambda n: Fraction(1, 2**n)
    assert Fraction(5, 4) ** 128 < 2**42
    assert (
        Fraction(2**32, 2**32 - 99)
        ** (45 * 2048 + 1022 + 300 * 128 + 2 * 768 + 96 * 128 + 56 * 128)
        < 2
    )
    assert 4 * 80 - 128 == 192
    assert p(256) + 127 * p(206) < p(198)
    assert 2**18 * p(220) * 2**36 * 16 < p(161)
    assert 2 * 5 * p(198) + p(181) + p(158) + 8 * p(160) + 8 * p(165) + p(161) + p(
        174
    ) < p(155)


def validate():
    assert len(Hs[27]) == 2019
    pool = Pool(set(range(512, 4096)) - Hs[27])
    first(pool)
    triples(pool)
    second(pool)
    third(pool)
    assert len(pool.free) == 551
    tested = list(checks(seeds))[27 * 33 :]
    assert len(tested) == 33 and all(d <= Hs[27] for d in tested)
    assert 924 - len(tested) == 891
    inside()
    charges()
    print("one early restriction, 551 unused cells, F3 B3 V3 T4 T5, price < 2^-155")


if __name__ == "__main__":
    validate()
