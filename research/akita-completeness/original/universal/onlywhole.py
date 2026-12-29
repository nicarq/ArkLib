from collections import defaultdict

assert __debug__


def layout(r):
    C = list(range(64 * r // 3, (64 * r + 63) // 3 + 1))
    F = [c for c in C if 3 * c >= 64 * r and 3 * c + 2 < 64 * r + 64]
    B = F[:4] + F[-4:]
    b = defaultdict(int)
    a = set()
    for t in range(110):
        for c in C:
            o = 256 * t + c - 16768
            if 0 <= o < 11264:
                for j in range(8):
                    w = (8 * o + j) // 11
                    if c in B:
                        b[w] += 1
                    else:
                        a.add(w)
    assert len(b) == 336 and sum(x == 11 for x in b.values()) == 176
    return [b[w] for w in b.keys() - a]


def loss(r, d):
    counts = layout(r)
    k = 64 * sum(min(x, 10) for x in counts) - 44 * d
    h = 325 * k - 14 * 64 * len(counts)
    return (h - 4400 * 2756) // 6500


for r in (0, 1, 2, 3, 4, 5, 10, 11):
    print(r, len(layout(r)), loss(r, 1536))
    assert loss(r, 1536) == (362 if r in (1, 4, 10) else 1061)
