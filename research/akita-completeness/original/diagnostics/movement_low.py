from itertools import product
from math import comb
from random import Random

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
    return len(widths), widths[-2:], len(chosen)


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
    return (width, int(missing.sum())), matrix


def _rank(rows):
    pivots = {}
    for row in np.packbits(rows % 2, axis=1):
        v = int.from_bytes(row.tobytes(), "little")
        while v:
            i = v.bit_length() - 1
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)


def _mul(a, b):
    v = 0
    for _ in range(3):
        if a & 1:
            v ^= b
        a >>= 1
        b = (b << 1) ^ (11 if b & 4 else 0)
    return v


def _check_sharpness():
    rows = [[x] + [y ^ _mul(s, x) for s in range(8)] for x, y in product(range(8), repeat=2)]
    for i in range(9):
        for j in range(i):
            assert len({(r[i], r[j]) for r in rows}) == 64
    f = [1 + sum(8*(v == 0)-1 for v in row) for row in rows]
    assert f == [64] + [0]*63
    assert 64 == 1 + 7*9
    assert 3585 * 4054 < 2**24


def _relaxed(parity):
    table = np.array([[_mul(a, b) for a in range(8)] for b in range(8)])
    assert all(sorted(row) == list(range(8)) for row in table[1:])
    seed = np.array(list(product(range(8), repeat=4)))
    forms = np.array(list(product(range(8), repeat=3)))
    out = np.broadcast_to(seed[:, :1], (4096, 512)).copy()
    for i in range(3):
        out ^= table[seed[:, i+1, None], forms[None, :, i]]
    weights = np.tile([1, 2, 2, 2], 128)
    rng = Random(69)
    results = []
    for shift in (4, np.array([rng.randrange(8) for _ in range(512)])):
        low = (2*(out ^ shift) + parity + 8) % 16 - 8
        energy = (low*low) @ weights
        results.append((int(energy.max()), int((energy >= 33642).sum())))
    assert results == [(50654, 2), (22106, 0)]
    print("pair relaxations", results, flush=True)


def _check_low(x, words, dense):
    _test_triples()
    _check_sharpness()
    assert _reserve(x, words) == ((930, [129763, 129756], 828) if dense else (106, [2, 0], 56))
    stats, matrix = _pair_depths(x, words)
    assert stats == ((None, 130753) if dense else (124, 0))

    parity = matrix.sum(axis=0) % 2
    even = matrix.T[parity == 0]
    ranks = (len(even), _rank(even), _rank(matrix.T), _rank(even[:, :124]))
    print("letter ranks", ranks, flush=True)
    assert ranks == ((425, 65, 112, 0) if dense else (257, 257, 512, 124))
    if not dense:
        _relaxed(parity)
        assert _rank(np.column_stack([even[:, :124], even.sum(axis=1)//2])) == 125
        assert sum(comb(257, t) for t in range(13)) <= 2**71
        assert sum(comb(257, t) for t in range(14)) > 2**71
        assert 2**124 * 4054 < 2**150
        weights = np.tile([1, 2, 2, 2], 128)[parity == 0].tolist()
        assert weights.count(1) == 64 and weights.count(2) == 193
        counts = [1]
        for w in weights:
            counts = [a+b for a, b in zip(counts + [0]*w, [0]*w + counts)]
        assert sum(counts[:21]) <= 2**71 < sum(counts[:22])
        assert 50654 - 21*28 == 50066
