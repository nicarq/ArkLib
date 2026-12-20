from itertools import product

Q = 2**32 - 99


def window(block):
    t1_start = (256 * 2048 * 3 + 110 * 512 * 8) // 128
    first_word = (block * 1024 - t1_start) * 128 // 8
    first, offset = divmod(first_word, 2048)
    assert (first, offset) == (8 * block - 124, 1024)
    assert divmod(first_word + 16384, 2048) == (first + 8, 1024)
    start = 2560 * 6 + 1024 * 256 * 11 // 2048
    assert start == 16768
    rows = range(first, first + 9)
    columns = {}
    for image in range(1024):
        parts = {}
        for slot in range(start + 11 * image, start + 11 * (image + 1)):
            row, col = divmod(slot, 256)
            if row in rows:
                parts.setdefault(row - first, set()).add(col)
        if parts:
            columns[image] = parts
    return columns


def target(mask, band):
    small = [0] + [64 + 128 * i for i in range(8)]
    lengths = [64] + [128] * 7 + [64]
    return {64 * band + (small[i] + j) // 16 for i in mask for j in range(lengths[i])}


def check_layout():
    for block in range(23, 29):
        columns = window(block)
        missing = [11 - sum(map(len, parts.values())) for parts in columns.values()]
        assert len(columns) <= 211 and max(missing) <= 10
        assert sum(missing) == [6, 6, 6, 6, 17, 17][block - 23]
        for parts, omitted in zip(columns.values(), missing):
            if omitted:
                assert len(parts) == 1 and set(parts) <= {0, 8}
        splits = [tuple(map(len, parts.values())) for parts in columns.values()
                  if len(parts) == 2 and (0 in parts or 8 in parts)]
        print("block", block, "images", len(columns), "missing", sum(missing),
              "endpoint splits", splits)
        if block < 27:
            continue
        assert 256 * (8 * block - 124) >= 16768
        for interior, band in product(range(1, 8), range(4)):
            mask = {0, interior, 8}
            active = target(mask, band)
            assert len(active) == 16
            for parts in columns.values():
                if interior not in parts or not set(parts) <= mask:
                    continue
                assert len(parts[interior]) > 4 or any(len(cols - active) > 1
                                                       for cols in parts.values())


def minimum_rank(n, ends, missing, r, a, f, u):
    j = f + u
    h = 2 * n - ends
    extra = missing + j * (4 * h - a + n - j) - (n - ends - f) * u
    return max(1, a, (16 * r - 3 * extra + 3 * n - 1) // (3 * n))


def survivors(n, ends, missing):
    h = 2 * n - ends
    shapes = list(product(range(n - ends + 1), range(ends + 1)))
    remaining = set()
    for (f, u), (g, v) in product(shapes, repeat=2):
        j, k = f + u, g + v
        t = j + k
        for d in range(max(1, f + g + max(u, v)), min(h - 1, t) + 1):
            w = 8 * d - t
            for a in range(max(0, w - 4 * h + k), min(w, 4 * h - j) + 1):
                b = w - a
                for r in range(w, 423):
                    x = minimum_rank(n, ends, missing, r, a, f, u)
                    y = minimum_rank(n, ends, missing, r, b, g, v)
                    if x + y <= r:
                        remaining.add((d, r, f, u, g, v))
    return remaining


def check_counts():
    for n in range(1, 6):
        assert not survivors(n, 0, 0)
    print("no live endpoints, no survivors for n = 1 through 5")
    for n in range(1, 4):
        for ends in range(1, min(2, n) + 1):
            actual = survivors(n, ends, [0, 10, 17][ends])
            expected = set() if n < 3 else {(1, r, 0, 1, 0, 1)
                                            for r in range(6, 7 if ends == 1 else 9)}
            assert actual == expected
            print("n", n, "endpoints", ends, "surviving (d,r,f,u,g,v)", sorted(actual))
    assert not survivors(3, 2, 6)
    print("n = 3, both endpoints, at most six missing, no survivors")


def check_cost():
    assert Q**(1024 * 422) > 1 << (32768 * 422 - 1)
    assert (8**20480 << 4095) < Q**2048
    tests = 6 * 4 * 512 * 2
    count = tests * 512
    projection = tests * 9 * 211 * 2
    assert (count << 2048) + projection < 1 << (4095 - 2023)
    print("raw new exceptions below 2^-2023 for", count, "codes and", projection, "projections")


if __name__ == "__main__":
    check_layout()
    check_counts()
    check_cost()
