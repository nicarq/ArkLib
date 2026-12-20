from collections import Counter
from math import gcd

if not __debug__:
    raise RuntimeError("Use assertions.")

Q = 2**32 - 99


def motif(k):
    if k == 1:
        return (0,) * 64
    if k <= 64:
        return tuple(range(k)) + (0,) * (64 - k)
    return tuple(i % k for i in range(128))


def labels(k):
    cycle = motif(k)
    cut = 1024 - max(k - 128, 0)
    return tuple(
        cycle[i % len(cycle)] if i < cut else 128 + i - cut for i in range(1024)
    )


def e0_windows():
    assert pow(Q, 1024, 11) == 3
    assert [pow(3, j, 11) for j in range(1, 6)] == [3, 9, 5, 4, 1]
    assert 2 * 14**2 < Q
    for p in (64, 128):
        n = 11 * p // 8
        assert gcd(n, 256) == p // 8 and n // gcd(n, 256) == 11
        assert gcd(n, 11) == 11 and n // 11 > 3
        assert max(len({(11 * i + j) // 8 for j in range(11)}) for i in range(p)) <= 3
        print(
            "root period, opening period, row shift, orbit",
            p,
            n,
            256 % n,
            n // gcd(n, 256),
        )
    step = {c for c in range(235) if c >= 128 and (c - 128) % 11 == 0}
    cross = {c for c in range(224) if (c in step) != (c + 11 in step)}
    assert cross == {117}
    assert len(set(range(176)) - cross) == 175
    for phase in range(64):
        flipped = {(16768 + 11 * i) % 256 for i in range(phase, 256, 64)}
        good = {
            c % 88
            for c in range(224)
            if c not in cross and c not in flipped and c + 11 not in flipped
        }
        assert len(good) == 88
    print(
        "signed phases", 64, "clean shift tests per phase", 88, "step crossing", *cross
    )
    bounds = []
    for k in range(2, 1025):
        m = motif(k)
        assert 1 in Counter(m).values()
        start = 11 * (1024 - max(0, k - 128))
        for r in range(5):
            if 2048 * r + 8 * 187 <= start:
                continue
            first = max(0, -((2048 * r - start) // 8))
            row = range(2048 * r + 8 * first, 2048 * r + 8 * 235)
            whole = sum(t % 11 == 0 and t + 10 < row.stop for t in row)
            bounds.append((235 - first, whole, k, r))
            assert whole > 2 * (12 + r)
    print(
        "fresh E0 tests, least whole columns and labels", len(bounds), min(bounds)[:2]
    )
    assert min(bounds)[0] >= 48 and min(v[1] for v in bounds) >= 34


def t0_windows():
    assert 16768 == 65 * 256 + 128
    starts = []
    for k in range(1, 1025):
        tau = labels(k)
        assert set(tau) == set(range(k))
        cut = 1024 - max(k - 128, 0)
        assert cut >= 128
        boundary = 16768 + 11 * cut
        r, c = divmod(boundary, 256)
        if r < 109 and c:
            starts.append((c, k))
        for v in range(66, 109):
            if v * 256 >= boundary:
                first = (v * 256 - 16768 + 10) // 11
                stop = ((v + 1) * 256 - 16768) // 11
                assert stop - first >= 22
                assert first >= cut
            elif v * 256 + 256 <= boundary and v >= 77:
                start = (v * 256 - 16768) // 11
                stop = ((v + 1) * 256 - 16768 - 1) // 11
                assert tau[start : stop + 1] == tau[start - 256 : stop + 1 - 256]
        assert (256 * 109 - 16768) % 11 != 0
    for r in range(66, 77):
        assert sum((c + 256 * r - 16768) % 11 == 0 for c in range(224, 235)) == 1
    assert len({(16768 - 256 * r) % 11 for r in range(66, 77)}) == 11
    assert (
        min(
            sum((c + 256 * r - 16768) % 11 == 0 for c in range(128))
            for r in range(66, 77)
        )
        > 0
    )
    assert all(256 - c >= 22 or c >= 235 for c, k in starts)
    print(
        "transition rows",
        len(starts),
        "short transitions",
        sum(c >= 235 for c, k in starts),
        "shortest",
        256 - max(starts)[0],
    )
    assert max(starts)[0] == 255


def projections():
    for j in range(512):
        positions = []
        for d in range(3):
            v = 171 * (j - d) % 512
            terms = []
            for b in range(16, 29):
                for h in (v, v + 512):
                    r, t = divmod(1024 * b + h - 15808, 128)
                    assert 0 <= r <= 108
                    index = r if r < 66 else 66 + (r - 66) % 11
                    terms.append((index, 2 * (t // 16) + t % 2))
            assert len({r for r, _ in terms}) == 26
            positions.append(set(terms))
        assert not positions[0] & positions[1]
    for c in range(256):
        slots = [
            (256 * r + c - 16768) % 11
            for r in range(65, 110)
            if 16768 <= 256 * r + c < 28032
        ]
        assert Counter(slots) == {j: 4 for j in range(11)}
    for r in range(65, 110):
        left = max(0, 256 * r - 16768)
        right = min(11 * 1024, 256 * (r + 1) - 16768)
        assert right // 11 - (left + 10) // 11 >= 1
    assert {(256 * r - 16768) % 11 for r in range(66, 77)} == set(range(11))
    used = set()
    for j in range(128):
        entries = {2048 * u + 16 * j + lane for u in range(11) for lane in range(16)}
        assert not entries & used and len(entries) == 176
        used |= entries
        assert sum(t // 256 % 11 == 10 for t in entries) == 16
    assert len(used) == 11 * 2048
    print("thirteen blocks in 512 columns, 52 low-middle and 26 high per column")
    print("44 old slots per column, 16 top entries per E1 test column")


def anchors(b, lo, h):
    out = []
    for i in range(1024):
        r, c = divmod(16768 + 11 * i, 256)
        count = sum(lo <= 3 * t - 64 * b <= 62 for t in range(c, min(c + 11, 256)))
        if r < 109 and count >= h:
            out.append(i)
    return out


def compression():
    small = [anchors(b, 32, 8) for b in range(6, 10)]
    assert all(small) and min(map(len, small)) >= 24
    shift = 64 * 11
    assert 640 + shift <= 1408 and shift > 640
    wide = [[i for i in anchors(b, 4, 9) if i % 128 < 59] for b in range(6, 10)]
    best = []
    for k in range(65, 1025):
        tau = labels(k)
        groups = [tau[h::128] for h in range(128)]
        parts = [tuple(g.index(x) for x in g) for g in groups]
        start = 59 if parts[59] == parts[66] else 67
        residues = range(start, start + 8)
        partition = parts[start]
        assert all(parts[h] == partition for h in residues)
        assert all(all(v[t] == v[partition[t]] for t in range(8)) for v in groups[:59])
        pool = {x for h in residues for x in groups[h]}
        assert len(pool) == 8 * len(set(partition))
        for g in groups:
            if any(g[t] != g[partition[t]] for t in range(8)):
                pool.update(g)
        for a in range(10):
            forbidden = pool | {
                x for p in range(64 * a + 4, 64 * a + 64) for x in groups[p // 11]
            }
            for b, candidates in enumerate(wide, 6):
                valid = [i for i in candidates if tau[i] not in forbidden]
                assert valid
                best.append((len(valid), k, a, b))
    print("narrow anchor counts", list(map(len, small)))
    print(
        "wide strip tests",
        len(best),
        "minimum usable anchors, rank, output, block",
        min(best),
    )


if __name__ == "__main__":
    e0_windows()
    t0_windows()
    projections()
    compression()
