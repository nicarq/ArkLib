from collections import Counter
from math import comb

assert __debug__
q = (1 << 32) - 99
trials = 170


def layout(r):
    columns = range(64 * r // 3, (64 * r + 63) // 3 + 1)
    whole = range((64 * r + 2) // 3, (64 * r + 64) // 3)
    assert len(columns) == 22
    assert len(whole) in (20, 21)
    assert all((c < 128) == (columns.start < 128) for c in columns)
    start = 66 if columns.start < 128 else 65
    words = set()
    scores = Counter()
    widths = Counter()
    for t in range(110):
        for c in columns:
            offset = 256 * t + c - 16768
            if offset < 0:
                continue
            if offset >= 11264:
                assert c >= 195
                continue
            assert start <= t < start + 44
            for i in range(offset * 8, offset * 8 + 8):
                g, j = divmod(i, 11)
                words.add(g)
                if c in whole:
                    scores[g] += 2 if j == 10 else 3
                    widths[t] += 256
    assert list(widths.values()) == [len(whole) * 2048] * 44
    assert len(words) == 744
    assert all(0 <= g < 8192 for g in words)
    tails = sum((8 * (g // 8) + (g + 1) % 8) not in words for g in words)
    loss = sum((32 - scores[g]) * 256 for g in words)
    return tails, loss, max(widths.values()) * 3


def margin(rank, count, tails, loss, ambiguity):
    bands = 11 - count
    cost = 4 * ((rank + min(rank // 4, 64 * tails)) // bands) + 4097
    return 32 * rank - 1 - loss - ambiguity - 44 * (cost + trials + 1)


if __name__ == "__main__":
    assert comb(128, 31) >= 2**98
    assert pow(q, 1024, 4096) == 1 and pow(q, 512, 4096) != 1
    assert pow(q, 64, 256) == 1 and pow(q, 32, 256) != 1
    assert 2 * 31**2 < q
    assert q**128 + 2 * q**64 < 2**4097
    assert (
        128 * 2048
        + (256 + 2048 + 2048 + 256 + 128 + 128 + 64 + 64) * 11
        + (2048 + 256 + 128 + 128) * 32
        <= 195 * 2048
    )
    assert (744 * 256 * 99) * 2 < 1 << 32
    assert trials + 1 <= 2 * 129
    assert 8 * 10 * 3 * 2 < 2**9
    for row in (0, 1, 2, 3, 4, 5, 10, 11):
        data = layout(row)
        thresholds = []
        for count in range(1, 6):
            d = 744 * 256
            while d >= 0 and margin(d, count, *data) >= trials:
                d -= 1
            thresholds.append(d + 1)
        if row in (1, 4, 10):
            assert thresholds == [86383, 100677, 126417, 186472, 190465]
            assert data == (72, 851968, 122880)
        else:
            assert thresholds == [68604, 80110, 100817, 149135, 190465]
            assert data == (72, 589824, 129024)
        print(row, data, thresholds)
