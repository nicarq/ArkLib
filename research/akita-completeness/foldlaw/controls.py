from itertools import product, combinations
from math import comb
from coverage import BLOCKS, window, entropy, list_bits, possible, Piece


def lanes():
    alph = tuple(product(range(-4, 4), repeat=2))
    assert len(alph) == 64
    masks = ((1, 0), (0, 1), (-1, 0), (0, -1))
    for a, b in masks:
        observed = {}
        collisions = 0
        for (u, v), (x, y) in product(alph, repeat=2):
            key = ((u+x) % 16, (v+y) % 16, (u+a*x-b*y) % 16, (v+a*y+b*x) % 16)
            if key in observed:
                collisions += 1
            observed[key] = (x, y)
        assert (a-1-b) % 2 == 0
        assert (len(observed) == 4096) == ((a, b) != (1, 0))
        assert not collisions or ((a-1) % 2 == b % 2 == 0)
        print("lane", a, b, len(observed), collisions)


def cuts():
    for b in BLOCKS:
        by_row = {}
        for i in range(1024):
            in_block, low = set(), set()
            for l in range(11):
                r, j = divmod(16768+11*i+l, 256)
                if 48*j < 1024*(b+1) and 48*j+48 > 1024*b:
                    in_block.add(l)
                    if 48*j//1024 == b:
                        low.add(l)
                    row = r
            if in_block:
                by_row.setdefault(row, []).append(Piece(len(in_block), len(low)))
        assert tuple(sorted(tuple(sorted(z)) for z in by_row.values())) == window(b)
    assert all(8*k//11 >= 4 for k in range(8, 12))
    print("independent index scan", len(BLOCKS))


def independent_budget():
    examined = 0
    for b, k in ((0, 8), (1, 9)):
        rows = window(b)
        for h in range(1, 12):
            m, top, extra, cost, saved = possible(rows, h)
            pair = h == 10
            for d in range(top+1):
                bits = list_bits((d+extra)//k)+130
                one = 2*bits < entropy(h)
                all_rows = m*bits < 32*d-cost
                use_pair = pair and 3*bits < 2*entropy(8) and m*bits < 32*d-cost+saved
                assert one or all_rows or use_pair
                examined += 1
    print("individual scalar ranks", examined)
    for v in range(1, 24449):
        h = v//2
        assert list_bits(v) == 4*(v+127)+comb(v+126, 127).bit_length()+4
        if h:
            assert comb(h+62, 63) <= comb(v+126, 127)
    print("Segre degree comparisons", 24448)


def shared_component():
    pairs = list(product(range(3), repeat=2))
    cases = 0
    for n in range(1, 10):
        for s in combinations(pairs, n):
            separate = any(a != x and b != y for (a, b), (x, y) in combinations(s, 2))
            common = any(len({p[j] for p in s}) == 1 for j in (0, 1))
            assert separate != common
            cases += 1
    print("two-factor patterns", cases)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to check the controls.")
    cuts()
    lanes()
    shared_component()
    independent_budget()
