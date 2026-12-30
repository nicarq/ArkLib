from itertools import product

import numpy as np

from physical import later


def _test_triples():
    for triple in product(range(16), repeat=3):
        labels = {(x & -x) & 7 for x in triple}
        sums = {sum(s*x for s, x in zip(signs, triple)) % 16
                for signs in product((-1, 1), repeat=3)}
        assert (labels == {1, 2, 4}) == (len(sums) == 8)
        if len(sums) == 8:
            for phase in range(16):
                squares = sum(((x + phase + 8) % 16 - 8)**2 for x in sums)
                assert squares == 8 * (22 - ((phase + sum(triple)) % 2))


def _reserve(x, words):
    grid = np.asarray(x, dtype=np.int16).reshape(30, 1024, 128)
    cover = []
    size = 3 * 1024 * 128
    target = (1 << size) - 1
    suffix = 0
    widths = []
    for row, word in enumerate(words):
        for k, sign in enumerate(later(word)):
            if not sign:
                continue
            c = np.roll(grid[row], k, axis=1)
            flags = (c & -c) & 7
            masks = np.packbits([flags == v for v in (1, 2, 4)])
            cover.append(int.from_bytes(masks.tobytes(), "little"))
    assert len(cover) == 930
    for mask in reversed(cover):
        suffix |= mask
        miss = np.unpackbits(np.frombuffer((target ^ suffix).to_bytes(size // 8, "little"),
                                           dtype=np.uint8)).reshape(3, -1)
        widths.append(int(miss.any(axis=0).sum()))
        if suffix == target:
            break
    uncovered = suffix
    chosen = []
    while uncovered:
        best = max(range(len(cover)), key=lambda j: (cover[j] & uncovered).bit_count())
        chosen.append(best)
        uncovered &= ~cover[best]
    verified = 0
    for i in chosen:
        verified |= cover[i]
    assert verified == suffix
    print("low", len(widths), widths[-2:], "greedy", len(chosen), flush=True)
    return len(widths), widths[-1], len(chosen)


def _pair_depths(x, words):
    grid = np.asarray(x, dtype=np.int16).reshape(30, 1024, 128)
    taps = []
    for row, word in enumerate(words):
        for k, sign in enumerate(later(word)):
            if not sign:
                continue
            c = np.roll(grid[row, [0, 512, 171, 683]], k, axis=1)
            c[:, :k] *= -1
            taps.append(c.ravel())
    matrix = np.stack(taps[::-1])
    reps = {(a, b) for a in range(1, 8) for b in range(1, 8)
            if (a, b) == min((u*a % 8, u*b % 8) for u in (1, 3, 5, 7))}
    assert len(reps) == 15
    i, j = np.triu_indices(512, 1)
    first = []
    for a in (1, 2, 4):
        hit = (a * matrix) % 8 == 4
        first.append(np.where(hit.any(axis=0), hit.argmax(axis=0)+1, 931))
    single = np.max(first, axis=0)
    depth = int(single.max())
    missing = np.maximum(single[i], single[j]) > 930
    for a, b in sorted(reps):
        live = np.flatnonzero(~missing)
        left, right = a*matrix, b*matrix
        for t in range(930):
            survive = (left[t, i[live]] + right[t, j[live]]) % 8 != 4
            live = live[survive]
            if not len(live):
                depth = max(depth, t+1)
                break
        missing[live] = True
    width = None if missing.any() else depth
    print("pairs", width, int(missing.sum()), flush=True)
    return width, int(missing.sum())

def _check_sharpness():
    def mul(a, b):
        v = 0
        for _ in range(3):
            if a & 1:
                v ^= b
            a >>= 1
            b = (b << 1) ^ (11 if b & 4 else 0)
        return v
    rows = [[x] + [y ^ mul(s, x) for s in range(8)] for x, y in product(range(8), repeat=2)]
    for i in range(9):
        for j in range(i):
            assert len({(r[i], r[j]) for r in rows}) == 64
    f = [1 + sum(8*(v == 0)-1 for v in row) for row in rows]
    assert f == [64] + [0]*63
    assert 64 == 1 + 7*9
    assert 3585 * 4054 < 2**24


def _check_low(x, words, dense):
    _test_triples()
    _check_sharpness()
    assert _reserve(x, words) == ((930, 129756, 828) if dense else (106, 0, 56))
    assert _pair_depths(x, words) == ((None, 130753) if dense else (124, 0))
