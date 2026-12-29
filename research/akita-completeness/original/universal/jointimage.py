from fractions import Fraction
from math import comb

from onewindow import (
    Pool,
    charges,
    clean,
    contractions,
    copies,
    first,
    grille,
    high_positions,
    inside,
    low,
    raw,
    t3,
    t4,
    third,
    triples,
    use,
)

assert __debug__

late_pairs = [
    3246,
    3248,
    3250,
    3252,
    3254,
    3256,
    3258,
    3260,
    3274,
    3276,
    3278,
    3280,
    3282,
    3290,
    3292,
    3294,
    3296,
    3298,
    3300,
    3302,
    3304,
    3306,
    3308,
    3310,
    3312,
    3314,
    3316,
    3318,
    3320,
    3322,
    3324,
    3326,
    3330,
    3332,
    3334,
    3336,
    3338,
    3342,
    3352,
    3354,
    3356,
    3358,
    3360,
    3362,
    3364,
    3366,
    3368,
    3370,
    3372,
    3374,
    3376,
    3378,
    3380,
    3382,
    3384,
    3386,
    3388,
    3390,
    3392,
    3394,
    3396,
    3398,
    3400,
    3402,
    3404,
    3406,
    3408,
    3410,
    3412,
    3414,
    3416,
    3418,
    3420,
    3422,
    3432,
    3444,
    3446,
    3448,
    3450,
    3454,
]
early = [
    ((23, 24), (0,), 3, [753, 754, 755, 856, 895, 909, 912]),
    ((25, 26, 27, 28), (0,), 7, [752, 774, 775, 781, 794, 795, 832, 833, 834, 835]),
    ((28, 29), (1, 2, 3), 5, [45, 48, 49, 128, 129, 130, 131, 136, 137]),
    ((23, 24), (1, 2, 3), 5, [673, 777, 898, 899, 910, 918, 919, 920, 923]),
    ((25,), (1, 2, 3), 4, [380, 720, 763, 772, 967, 983]),
    ((26, 27), (1, 2, 3), 5, [173, 212, 256, 466, 562, 642, 648, 768, 903]),
]
aligned = [
    ((60, 26, 28), (61, 26, 26), (62, 26, 25)),
    ((63, 26, 28), (64, 26, 25), (65, 26, 25)),
    ((66, 26, 24), (67, 26, 25), (68, 28, 25)),
    ((69, 26, 24), (70, 26, 25), (71, 28, 25)),
    ((72, 26, 25), (73, 26, 25), (74, 26, 25)),
    ((75, 26, 25), (76, 26, 27), (77, 27, 25)),
    ((78, 26, 27), (79, 24, 25), (80, 27, 26)),
    ((81, 26, 27), (82, 28, 25), (83, 26, 25)),
    ((84, 26, 27), (85, 28, 25), (86, 26, 25)),
    ((87, 26, 24), (88, 26, 25), (89, 27, 25)),
]
ybits = [518, 524, 525, 605, 614, 615, 636, 638, 639, 653, 677]
coupled = [6]
middle3 = [368, 369, 371, 381, 448, 449, 450, 451, 456, 457]
seven = [112, 113, 115, 192, 198, 200, 275, 277]
last3 = [21, 26, 27, 29, 36, 37, 38, 39]
outer2 = [705, 707, 1899, 2082, 2241, 2243]
z23 = [148, 154, 188, 190, 196, 202, 206, 208, 210, 214, 234, 254]
z456 = [150, 152, 156, 158, 176, 178, 180, 184, 186, 232, 236, 244, 248]
delayed = [194, 197, 215, 268, 272, 273, 439, 453]
binary = [18, 20, 28, 106, 107, 110, 111, 114, 149, 155, 175]
a456 = [
    (0, 6, 6, 5),
    (8, 5, 5, 6),
    (24, 5, 5, 6),
    (32, 6, 6, 5),
    (34, 5, 5, 6),
    (42, 5, 4, 5),
    (56, 5, 5, 5),
    (58, 5, 4, 4),
    (90, 5, 6, 5),
    (94, 5, 6, 6),
]
a7 = [
    (2, 5, 6, 5),
    (4, 6, 5, 4),
    (48, 6, 6, 5),
    (52, 5, 5, 5),
    (104, 5, 6, 5),
    (116, 6, 4, 4),
    (118, 5, 5, 5),
    (120, 6, 5, 4),
]
raw4 = [118, 157, 174, 177, 181, 185, 187, 191, 199, 203, 207]
outer31 = [561, 567, 571, 607, 617]
outer32 = [75, 95, 305, 331, 351]
b4567 = [(10, 4), (14, 4), (22, 5), (30, 4), (50, 5), (108, 4), (122, 4)]
y4567 = [51, 109, 117, 119, 121, 123]
w46 = [2, 33, 43, 48, 53, 116, 120]
w57 = [3, 5, 11, 15, 23, 25, 31]


def source_cost():
    assert 2**87 <= comb(64, 31) * comb(33, 10)
    assert 20 * 1024 - 15808 == 36 * 128 + 64 and 21 * 1024 - 15808 == 44 * 128 + 64
    columns = {
        c for c in range(1408, 2560) if 37 * 256 <= 6 * c and 6 * c + 5 < 44 * 256
    }
    assert columns == set(range(1579, 1877))
    rank = 1024 - (2560 - 1408 - len(columns))
    assert rank == 170
    q = 2**32 - 99
    assert 2 * 4**2 < q and q % 8 == 5
    assert 4096 * Fraction(1, 2 ** (41 * rank)) + Fraction(1, q**2048) < Fraction(
        1, 2**6950
    )


def free(i):
    if not 0 <= i < 2400:
        return False
    s, b = divmod(i // 8, 10)
    return s >= 23 or (b >= 4 and (s < 12 or s in (14, 15)))


def common_value(pool):
    (b,) = coupled
    assert 6 <= b < 10
    guards = set()
    targets = set()
    for j in range(512):
        i = 512 * 9 + j - 3312
        s, t = divmod(i // 8, 10)
        assert 16 <= s <= 22
        if t == b:
            (targets if s == 20 else guards).add(j)
    assert len(targets) == 8 and len(guards) == 40
    use(pool, t3(targets), t3(guards))
    contractions(7, 1, 8, 4, 512)


def exterior(pool):
    common_value(pool)
    for rows, J, k in [([6, 8], middle3, 7), ([7], seven, 4), ([11], last3, 4)]:
        assert len(set(J)) == len(J)
        assert all(0 <= j < 512 and free(512 * r + j - 3312) for r in rows for j in J)
        use(pool, t3(J))
        contractions(7, len(rows), len(J), k, 512)
    assert all(free(i) for i in outer2)
    use(pool, set(outer2), t3([(3312 + i) % 512 for i in outer2]))
    contractions(1, 1, len(set(outer2)), 4, 512)
    for bands, prev, J in [([2, 3], [], z23), ([4, 5, 6], [2, 3], z456)]:
        assert all(64 <= j < 256 and j % 2 == 0 for j in J) and len(set(J)) == len(J)
        affected = {1808 + 128 * r + j // 2 for r in range(4) for j in J}
        assert all(free(i) for i in affected)
        H = (
            affected
            | copies(256, bands, [j + 1 for j in J])
            | copies(256, prev, [j + a for j in J for a in (0, 1)])
        )
        use(pool, copies(256, bands, J), H)
        contractions(len(bands), 4, len(J), 8, 512)
    assert len(delayed) == len(set(delayed))
    assert all(32 <= c < 512 and free(1808 + c) for c in delayed)
    use(
        pool,
        t3(delayed),
        {1808 + c for c in delayed}
        | t4([2 * c % 256 + a for c in delayed for a in (0, 1)]),
    )
    contractions(7, 1, len(delayed), 4, 512)
    assert len(binary) == len(set(binary)) and all(0 <= j < 180 for j in binary)
    use(pool, t4(binary))
    contractions(5, 1, len(binary), 7, 128)


def window():
    pool = Pool(range(512, 4096))
    derived = set(range(752, 760)) | set(range(768, 800)) | set(range(832, 836))
    first(
        pool, {j + i for j in late_pairs for i in range(2)}, set(ybits), derived, early
    )
    triples(pool, aligned)
    exterior(pool)
    third(pool, (a456, a7, raw4, outer31, outer32, b4567, y4567, w46, w57))
    return set(range(512, 4096)) - pool.reserved


def z4(J, r, band, g):
    assert set(J).isdisjoint({128 * r + j // 2 - 256 * band for j in J})
    for j in J:
        c = 128 * r + j // 2
        if c < 32:
            assert band == 1 and free(2320 + c)
        else:
            assert free(1808 + c)
    low(len(J), g, 255, 512, 10)


def high(C):
    H = high_positions(C)
    targets = [j for j in H if 336 <= 256 + j < 384]
    assert len(targets) >= 27
    assert all(204 <= (512 * 9 + 256 + j - 3312) // 8 < 210 for j in targets)
    grille(len(targets), 7, 255, 4)
    for g, r in enumerate([6, 7, 8, 10], start=8):
        J = [j for j in H if free(512 * r + 256 + j - 3312)]
        assert len(J) >= 80
        grille(len(J), g, 255, 4)
    for r in range(4):
        z4(clean(H, 256, r, 1), r, 1, 12 + r)
    for r in (4, 5, 6):
        raw(H, 256, r, 1108, 672, 7, 12 + r, 255)
    grille(len(H & set(range(180))), 19, 255, 1)


def interior():
    inside(high)
    A = set(range(128, 256)) - set(range(154, 161))
    for r in range(4):
        z4(clean(A, 256, r, 0), r, 0, 3 + r)


def validate():
    source_cost()
    W = window()
    assert len(W) == 2053
    assert all(free(1808 + c) for c in range(32, 512))
    assert all(free(2320 + c) for c in range(80))
    interior()
    charges()
    print("joint restriction", len(W), "cells, no separate row test")


if __name__ == "__main__":
    validate()
