from collections import Counter


def live_positions(rows, columns):
    live = set()
    for c in columns:
        live.update(range(6 * c, 6 * c + 6))
    for r in rows:
        live.update(range(16768 + 11 * r, 16768 + 11 * r + 11))
        live.update((11 * r + d) // 8 + 15360 for d in range(11))
    if rows:
        live.update(range(109 * 256 + 128, 109 * 256 + 195))
    return live


def column_counts(rows, columns):
    return Counter(x % 256 for x in live_positions(rows, columns))


def source(rows, columns):
    live = live_positions(rows, columns)
    cols = {k % 256 for k in live}
    rs = {k // 256 for k in live}

    def cost(x):
        if x < 12288:
            return ("h" if x // 16 % 3 == 2 else "f") if x // 48 in cols else "z"
        if x < 15808:
            return "f" if (x - 12288) // 32 in rs else "z"
        if x < 29696:
            return "t" if (x - 15808) // 128 in rs else "z"
        return "f"

    return [
        tuple(
            sum(cost(r + 512 * k) == kind for k in range(60))
            for kind in ["f", "h", "t"]
        )
        for r in range(512)
    ]
