q = 2**32 - 99
assert 6 * 33 ** (2 * (8 * 128 + 511)) * 2**890 < q ** (640 - 128)
for r in range(16, 23):
    first = 4 + 8 * (r - 16)
    groups = []
    for t in range(first, first + 9):
        j = max(0, 128 * (t - first) - 64)
        peers = set()
        for u in range(16, 23):
            a = t + 8 * (u - r)
            start = 1024 * u + j - 15808
            assert start // 128 == (start + 63) // 128 == a
            assert start % 128 == (64 if t == first else 0)
            assert 0 <= j <= 960 and 0 <= a < 65
            peers.add(a)
        if t < first + 8:
            assert len(peers) == 7 and all(peers.isdisjoint(g) for g in groups)
            groups.append(peers)
    assert 2 * (65 - len(groups)) == 114
print("Full high projection checked for seven raw row positions.")
