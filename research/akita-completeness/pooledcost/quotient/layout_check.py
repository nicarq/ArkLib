from collections import defaultdict
from total import scenarios, A1


def physical(i, r0, free, extra, eight):
    f = defaultdict(int)

    def offer(start, n, g):
        for j in range(start, start + n):
            p = j % 1024
            f[p] = max(g, f[p])

    for a, b, g in [
        (0, 64, 2266),
        (192, 224, 2065),
        (352, 384, 2266),
        (416, 448, 3944),
        (432, 752, 2266),
        (768, 832, 2266),
        (840, 1024, 2266),
    ]:
        offer(a, b - a, g)
    for k, g in A1:
        offer(k * 16, 16, g)
    for t in range(32):
        c = 152 + (6 + i // 128) // 8 + t
        offer(48 * c, 16, 7188 if eight else 6991 if c in (152, 184) else 7430)
    rows = {r0}
    if free:
        offer(15808 + 109 * 128, 128, 9333)
    else:
        offer(12288 + 3 * 32, 64, 1888)
        rows.update({3, 4})
    if r0 < 55:
        offer(352 + 16 * (r0 >= 27), 16, 9519)
    if not free:
        offer(352, 16, 9519)
    for u in range(11):
        r, c = divmod(16768 + 11 * i + u, 256)
        offer(48 * c, 16, 9519)
        offer(48 * c + 16, 16, 7801)
        offer(12288 + r * 32, 32, 8231)
        if r < 109:
            rows.add(r)
    if extra >= 0:
        rows.add(extra)
    for r in rows:
        offer(15808 + 128 * r, 128, 9519)
    return f


if __name__ == "__main__":
    for eight in [False, True]:
        unique = {}
        best = min(scenarios(eight))
        for v, i, r, b, e in scenarios(eight):
            signature = i, r % 8, 0 if r < 27 else 1 if r < 55 else 2, b, e
            if signature not in unique:
                unique[signature] = sum(physical(i, r, b, e, eight).values())
            assert unique[signature] == v
        print(eight, "distinct checks", len(unique), "minimum", best)
        f = physical(*best[1:], eight)
        print(
            "minimum coverage by price",
            sorted(
                (v, sum(f[p] == v for p in range(1024))) for v in set(f.values()) | {0}
            ),
        )
