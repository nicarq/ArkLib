from check import all_masks
from two_short import capacity, profiles

for e in (1, 2):
    h = 8 - e
    a = h - 2
    k = 4 * (2 * h + e)
    m = (0, 10, 17)[e]
    count = 0
    floor = 7 * a + 8
    for vals in all_masks(8, e):
        for b in range(23, 29):
            for band in range(4):
                table = profiles(set(vals), b, band)
                for o in range((8 * k + m - 11 * floor) // 3 + 1):
                    H = k + o
                    best = capacity(table, o, H, H, 0, 0, h, 0)
                    for u in range(1 + (e == 2)):
                        for p in range(floor + o + 3 * u, best + 1):
                            assert capacity(table, o, H, p, a, u, h, 0) < p, (
                                vals,
                                b,
                                band,
                                o,
                                p,
                                u,
                            )
                    count += 1
    print("eight live, endpoints", e, "outside and layout choices", count)
print("all eight-live rank h-2 cases excluded")
