from nearjoint import p
from twohole import entropy

assert __debug__


def calc(b, r, safe):
    W = {u for u in safe if (64 * r + u) % 3 == 0}
    mods = {(64 * r + u) // 3: 256 if u + 1 in safe else 16 for u in W}
    J = {j for u in W for j in (u, u + 1) if j in safe}
    used = {32 * (i - 12) + j // 2 for j in J for i in (14, 15)}
    assert not used & {65, 109}
    assert all(
        not 129 <= (64 * j + u) // 3 <= 140
        for j in (range(12) if r == 6 else set(range(12)) - {6})
        for u in J
    )
    C = sorted(mods)
    assert all(
        (64 * j + u) // 3 not in C
        for j in (range(12) if r == 6 else set(range(12)) - {6})
        if j != r
        for u in J
    )
    ts = set(range(66, 109)) - used

    def good(t):
        E = {(8 * (256 * t - 16768 + z) + j) // 11 for z in C for j in range(8)}
        P = {(11 * i + j) // 8 % 1408 for i in E for j in range(11)}
        return all(p < 640 and p // 64 != b for p in P)

    ts = sorted(t for t in ts if good(t))
    return C, mods, ts


small = set(range(39, 64))


def score(ts, C, mods, m):
    bits = extra = 0
    groups = set()
    for t in ts[:m]:
        digits = {8 * (256 * t - 16768 + c) + j for c in C for j in range(8)}
        G = {u // 11 for u in digits}
        assert G.isdisjoint(groups)
        groups |= G
        extra += sum(11 * i + 10 not in digits for i in G) * 256
        bits += sum(
            256 * entropy(m, 4 if u % 11 == 10 else 8, mods[(u // 8 + 16768) % 256])
            for u in digits
        )
    return bits // (1000 * m) - (extra + 2) // 3


def response():
    for r in range(12):
        out = []
        for b in range(4, 10):
            C, mods, ts = calc(b, r, small if r == 6 else set(range(28, 64)))
            m = min(8, 2 * (len(ts) // 2))
            assert m >= 6 and (r != 6 or m == 8)
            assert len(C) == (9 if r == 6 else 12)
            bits = score(ts, C, mods, m)
            d = 2558 + 4088 + 64 * (22 - int(r != 6))
            out.append((bits - 8 * d - 2048, b, len(ts), m))
        assert min(out)[0] >= 5487
        print("response", r, min(out))


def large():
    for i in range(8):
        hits = {(16768 + 1408 * i + j) // 256 for j in range(256, 640)}
        assert len(hits) == 2 and 66 <= min(hits) <= max(hits) <= 106
        slots = {
            u
            for u in range(256, 640)
            if all(
                32 * (row - 12) + u % 64 // 2 not in hits | {109} for row in (14, 15)
            )
        }
        assert len(slots) >= 348
    results = []
    for r in range(2, 257):
        cost = 66 * r if r < 64 else 66 * 128
        rank = 8 * 348 * r - cost - 2558
        results.append(2 * rank - 8 * (2 + 64 * r))
    print("large", min(results))
    assert min(results) >= 4700


def small_rank():
    for row, ts, clean in ((14, range(78, 96), 1920), (15, range(96, 109), 1152)):
        slots = [(256 * t - 16768 + j) % 1408 for t in ts for j in range(256)]
        assert all(16768 <= 256 * t and 256 * (t + 1) <= 28032 for t in ts)
        assert (
            min(sum(p < 640 and p // 64 != b for p in slots) for b in range(4, 10))
            == clean
        )
        base = 32 * 64 * len(ts)
        removed = 8 * (len(slots) - clean)
        rank = base - 2558 - 10 * 128 - removed
        bits = 4 * rank - 4096 - 8 * 66
        assert bits >= 16888
        print("small", row, rank, bits)


def check():
    large()
    small_rank()
    response()
    late = 4 * (192 * 64 - 2558 - 4088 - 29 * 128) - 4096
    assert late == 3624
    assert p(1290) + p(187) + 4 * p(178) + 2**35 * p(late) < p(175)
    print("joint exception below 2^-175")


if __name__ == "__main__":
    check()
