from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import csv


def alignments():
    lines = Path("addresses.log").read_text().splitlines()
    total = 0
    for r in range(4):
        starts = [64*a+28+8*r for a in range(10)]
        residues = [{j//11 for j in range(max(32, x), x+8)} for x in starts]
        masks = [sum(1 << a for a, rem in enumerate(residues) if i%128 in rem)
                 for i in range(1024)]
        assert max(s.bit_count() for s in masks) == 1
        touched = Counter()
        for i, j in combinations(range(1024), 2):
            affected = masks[i] | masks[j]
            free = 10
            while affected:
                a = affected.bit_length()-1
                affected ^= 1 << a
                if not residues[a] <= {i%128, j%128}:
                    continue
                free -= 1
                if starts[a] == 28:
                    touched["short"] += 1
                else:
                    touched["shared" if i%128 == j%128 else "split"] += 1
            touched["free"] += free
        line, = [t for t in lines if t.startswith(f"T1 {r} ")]
        assert list(map(int, line.split()[-4:])) == [touched[key] for key in ("free", "split", "short", "shared")]
        total += sum(touched.values())
    assert total == 20951040
    print("direct pair and output counts", total)


def rank_certificate():
    p = F(1)
    chances = {}
    for t in range(2, 716, 2):
        p *= F(t-1, t)
        chances[t] = 4*p
    result = []
    prev = 715
    for d in range(1, 2049):
        while prev >= 10:
            test = prev-1 if prev%2 else prev-2
            if chances[test]**d > F(1, 2**21):
                break
            prev = test
        result.append(prev)
    with Path("ranks.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    recorded = {}
    for row in rows:
        lo, hi, t = map(int, row.values())
        for j in range(lo, hi+1):
            assert j not in recorded
            recorded[j] = t
    assert recorded == dict(enumerate(result, 1))
    assert 41*715-sum(result) == 1
    assert 41*714-sum(min(714, t) for t in result) <= 0
    print("rank prices recomputed by central probability recurrence", sum(result), "margin", 41*715-sum(result))


def small_moments():
    vectors = [(1, 0), (0, 1), (2, 1), (1, -1)]
    bases = [(x, y) for x, y in combinations(vectors, 2) if x[0]*y[1] != y[0]*x[1]]
    p = F(3, 8)**2
    cases = 0
    for arrangement in combinations_with_replacement(bases, 4):
        cases += 1
        columns = [v for basis in arrangement for v in basis]
        counts = Counter({(0, 0): 1})
        for x, y in columns:
            nxt = Counter()
            for (u,v), mass in counts.items():
                for s in (-1, 1):
                    nxt[u+s*x, v+s*y] += mass
            counts = nxt
        assert F(max(counts.values()), 256) <= p
    assert cases == 126
    repeated = Counter((sum(signs), 0) for signs in product((-1, 1), repeat=8))
    assert F(max(repeated.values()), 256) > p
    print("126 four-basis tests passed, parallel columns exceed the two-dimensional bound")


if __name__ == "__main__":
    alignments()
    rank_certificate()
    small_moments()
