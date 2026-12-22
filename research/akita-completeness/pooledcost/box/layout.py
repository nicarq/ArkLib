from multipliers import table


def ranges():
    offset = 3 * 256 * 2048 + 110 * 512 * 8 + 110 * 2048 * 8
    start = offset - 29 * 1024 * 128
    end = start + 8 * 512
    assert (start, end) == (192 * 128, 224 * 128)
    for a in range(10):
        read = {64 * a + i // 2048 for i in range(start, end)}
        assert read == {64 * a + 12, 64 * a + 13}
        assert len(read | set(range(32))) <= 34
    digits = {
        start + 512 * l + 128 * v + i
        for l in range(8)
        for v in range(4)
        for i in range(128)
    }
    assert digits == set(range(start, end))
    print("Q1 start and end within block in small entries", start // 128, end // 128)


def digits():
    n = 0
    layers = 0
    for row in range(66, 109):
        a = table(row)
        low = 256 * row - 16768
        keep = [
            g
            for g in range(8192)
            if 11 * g // 8 >= low and (11 * g + 10) // 8 < low + 256
        ]
        assert len(keep) in (185, 186)
        seen = [set() for _ in range(8)]
        for g in keep:
            for l in range(10):
                h, m = divmod(11 * g + l, 8)
                seen[m].add(h - low)
                assert h - low in a[m]
                if m == 7:
                    continue
                layers += 1
                for k in range(16):
                    t = m * 16 + k
                    for i in (0, 15):
                        pos = 256 * (11 * g + l) + 16 * k + i
                        assert pos // 2048 == h
                        assert pos % 2048 == 16 * t + i
                        assert (pos + 256) // 2048 == h
                        assert (pos + 256) % 2048 == 16 * (t + 16) + i
            n += 1
        assert seen == [set(t) for t in a]
    print("whole groups, nonwrapping differences", n, layers * 256)


def dual():
    pairs = 0
    for t in range(112):
        real = {}
        for i, multiplier in ((t + 16, 1), (t, -8)):
            for j in range(127):
                k = i + j - 128
                if k >= 0:
                    assert k < 126
                    real[j, k] = multiplier
        transpose = {}
        for k in range(126):
            for d, multiplier in ((14, 1), (-2, -8)):
                i = t + d - k
                if 0 <= i <= 126:
                    transpose[126 - i, k] = multiplier
        assert real == transpose
        pairs += len(real)
        for j in range(10):
            first = t + 14 - j
            assert 0 <= first < 127
            assert real[126 - first, j] == 1
            assert all(126 - m <= first for m, i in real if i >= j)
    print("checked coefficient pairs, possible leading indices", pairs, 10)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    ranges()
    digits()
    dual()
