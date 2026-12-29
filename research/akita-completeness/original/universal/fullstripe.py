from collections import Counter

assert __debug__


def check(r):
    C = list(range(64 * r // 3, (64 * r + 63) // 3 + 1))
    F = [c for c in C if 3 * c >= 64 * r and 3 * c + 2 < 64 * r + 64]
    raw = set()
    b = Counter()
    for t in range(110):
        for c in C:
            o = 256 * t + c - 16768
            if 0 <= o < 11264:
                for j in range(8):
                    w = (8 * o + j) // 11
                    raw.add(w)
                    if c in F:
                        b[w] += 1
    assert len(raw) == 744
    packets = {w // 8 for w in raw}
    N = len(b) * 64
    D = sum(min(10, x) for x in b.values()) * 64

    def threshold(h):
        return (325 * (D - 44 * 64 * h) - 14 * N - 2756 * 4400) // (20 * 325)

    assert len(packets) == 128
    assert threshold(128) == (626 if len(F) == 20 else 1645)
    assert max(h for h in range(500) if threshold(h) >= 0) == (
        132 if len(F) == 20 else 139
    )
    print(
        r,
        len(F),
        len(packets),
        N,
        D,
        threshold(128),
        threshold(0),
        max(h for h in range(500) if threshold(h) >= 0),
    )


for r in (0, 1, 2, 3, 4, 5, 10, 11):
    check(r)
