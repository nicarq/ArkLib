"""Exact integer checks for rowhash.md: layout, the three counting conditions, the 5.1 family.

Standard library only. Every line printed is asserted or computed exactly.
"""
import itertools
import random
from collections import Counter
from fractions import Fraction as F

Q = 2**32 - 99
BASE, SLOTS, WIDTH = 16768, 11, 256


def images(b):
    lo, hi = WIDTH * (8 * b - 124), WIDTH * (8 * b - 115)
    return [i for i in range(1024) if BASE + SLOTS * i < hi and BASE + SLOTS * i + SLOTS > lo]


def row_pieces(k):
    lo, hi = WIDTH * k, WIDTH * (k + 1)
    out = []
    for i in range(1024):
        a, b = max(lo, BASE + SLOTS * i), min(hi, BASE + SLOTS * i + SLOTS)
        if a < b:
            out.append((i, a - lo, b - a))
    return out


def layout():
    sizes = {b: len(images(b)) for b in range(23, 29)}
    assert sizes == {23: 82, 24: 210, 25: 210, 26: 210, 27: 211, 28: 211}
    print("T0 images per block:", sizes)
    single = {}
    for k in range(65, 109):
        for i, col, n in row_pieces(k):
            if n == 1:
                single[k] = (i, col)
    assert sorted(single) == [67, 74, 78, 85, 89, 96, 100, 107]
    for k, (i, col) in sorted(single.items()):
        blocks = [b for b in range(23, 29) if 8 * b - 124 <= k <= 8 * b - 116]
        whole = [b for b in blocks if 8 * b - 124 < k < 8 * b - 116]
        print(f"S1 row {k}: image {i} leaves one slot in column {col}; row lies in blocks {blocks}, whole in {whole}")
    for k in range(66, 109):
        full = sum(n == SLOTS for _, _, n in row_pieces(k))
        assert 22 <= full <= 23
    print("complete images per S1 row 66..108: 22 or 23, so the fresh rank of one row is at most 46")
    assert all(BASE + SLOTS * i >= WIDTH * 65 for i in images(24))
    print("blocks 24-28 read S1 rows 68..108 only, all supplied by T0")


def c1():
    """Whole nine rows free modulo a list of dimension a per sign (count of frequency (1))."""
    def f(j, a):
        return 249 * j + (9 - j) * (a + j)
    for a in range(212):
        assert max(range(9), key=lambda j: f(j, a)) == 8
    need = lambda a: next(r for r in range(1000) if 16 * r > 64 + 3 * f(8, a))
    print("C1: least total rank r with 16r > 64 + 3(1992 + a + 8):",
          {a: need(a) for a in (0, 18, 64, 128, 192, 210, 211)})
    assert need(210) == 419 and need(211) == 419 and need(0) == 380
    print("C1 at full rank: 210 images give r = 420 >= 419 and 211 images give 422 >= 419; "
          "at a = 210 one lost dimension in each sign gives 418 < 419")


def c3():
    """One row free given all others: bits = 32768 (rho - 4) - 6144 (a + n_other) - 2."""
    def need(a, others=8):
        return next(rho for rho in range(200) if 32768 * (rho - 4) - 6144 * (a + others) - 2 >= 2048)
    print("C3: least fresh rank of the designated row, list dimension a:",
          {a: need(a) for a in (0, 18, 64, 128, 192, 203, 204, 211)})
    assert need(0) == 6 and need(211) == 46
    print("C3 with nine more fixed rows observed (a + 17):", {a: need(a, 17) for a in (0, 18, 64, 128, 192)})


def rank_mod(rows, p):
    rows = [r[:] for r in rows]
    r = 0
    for c in range(len(rows[0])):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] % p), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c], p - 2, p)
        rows[r] = [t * inv % p for t in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] % p:
                f = rows[i][c]
                rows[i] = [(s - f * t) % p for s, t in zip(rows[i], rows[r])]
        r += 1
    return r


def family51():
    """M[i, 64a + (i mod 64)] = 1 on I_b: classes i mod 64, 704 digit-slot variables."""
    assert pow(Q, 1024, 11) == 3 and min(e for e in range(1, 11) if pow(3, e, 11) == 1) == 5
    print("q^1024 = 3 mod 11 has order 5: X^11 - 1 has factors of degree 1, 5, 5 over each component field")
    for b in range(24, 29):
        k0 = 8 * b - 124
        res = [((WIDTH * k - BASE) // 64) % 11 for k in range(k0, k0 + 9)]
        assert all((WIDTH * k - BASE) % 64 == 0 for k in range(k0, k0 + 9)) and len(set(res)) == 9
        assert set(i % 64 for i in images(b)) == set(range(64))

        def psi(lam):
            m = [[0] * 11 for _ in range(4)]
            for e in range(4):
                for l, r in zip(lam, res):
                    m[e][(r + e) % 11] += l
            return m
        low = sum(rank_mod(psi(lam), 3) < 4 for lam in itertools.product(range(3), repeat=9) if any(lam))
        assert low == 0
    print("blocks 24-28: for all 19682 nonzero combinations over F_3 the 4 x 11 block matrix has rank 4")
    b, p = 24, 3
    k0 = 8 * b - 124
    rng = random.Random(5)
    for trial in range(3):
        lam = [rng.randrange(p) for _ in range(9)] if trial else [0, 0, 1, 0, 0, 0, 0, 0, 0]
        m = [[0] * 704 for _ in range(WIDTH)]
        for l, k in zip(lam, range(k0, k0 + 9)):
            for j in range(WIDTH):
                m[j][(WIDTH * k + j - BASE) % 704] += l
        assert rank_mod(m, p) == 256
    print("block 24: the full 256 x 704 system has rank 256 for three combinations over F_3")
    split = [lam for lam in itertools.product(range(23), repeat=3)
             if any(lam) and rank_mod([[(lam[0] + lam[1] * pow(2, (j - e), 23) + lam[2] * pow(4, (j - e), 23)) % 23
                                        for j in range(11)] for e in range(4)], 23) < 4]
    print(f"control over F_23, where X^11 - 1 splits: all {len(split)} nonzero vectors spanned by three eigenvectors give rank below 4")
    assert len(split) == 23**3 - 1
    nu, rho, r = 704, 256, 128
    bits = 3 + 8 * 32768 + 6144 * (nu - rho) - 32768 * r
    print(f"C2 for the 5.1 family: log2 P(bad) <= 3 + 262144 + 6144*{nu - rho} - 32768*{r} = {bits}")
    assert bits == -1179645
    for size in (210, 211):
        amax = max(a for a in range(257) if 3 + 262144 + 6144 * (2304 - (256 - a)) - 32768 * (2 * size - 4) < 0)
        print(f"C2 for {size} independent rows: passes for list dimension a <= {amax}")


def census():
    cls = lambda b: 'T' if 23 <= b <= 28 else 'F' if 16 <= b <= 22 else 'Z' if b <= 5 or 10 <= b <= 14 else 'N'
    tot = Counter()
    shapes = Counter()
    for j in range(512):
        u0 = (j // 8 - 30) % 64
        cells = [divmod(u, 10) for u in range(u0, 300, 64)]
        assert len({a for _, a in cells}) == len(cells) and len({a % 2 for _, a in cells}) == 1
        key = []
        for b, a in cells:
            tot[cls(b), a >= 4] += 1
            key.append(cls(b) + ('h' if a >= 4 else 'l'))
        shapes[' '.join(sorted(key))] += 1
    assert sum(tot.values()) == 2400
    print("cells by source class and high row (a >= 4):", dict(sorted(tot.items())))
    high_t1 = sum(c for s, c in shapes.items() if 'Th' in s)
    print("columns with a high-row cell in blocks 23-28:", high_t1,
          "; of these with a second high-row cell in blocks 16-22:", sum(c for s, c in shapes.items() if 'Th' in s and 'Fh' in s),
          "; with a high-row cell in blocks 0-5, 10-14:", sum(c for s, c in shapes.items() if 'Th' in s and 'Zh' in s))
    for s, c in sorted(shapes.items(), key=lambda t: -t[1]):
        print(f"  {c:4d} columns: {s}")


def hashing():
    assert F(2**32, Q) ** (1024 * 422) < 2
    for rows, words in ((1, 2048), (6, 2048), (6, 1024), (3, 2048)):
        print(f"split hash: {rows} images from {words} uniform words: distance <= (1/2) q^-{(words - 128 * rows) // 2}"
              f" < 2^-{31 * (words - 128 * rows) // 2}")


if __name__ == '__main__':
    layout()
    c1()
    c3()
    family51()
    census()
    hashing()
    print("ALL ASSERTIONS PASSED")
