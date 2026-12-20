"""Check the combinatorial steps independently of the entropy calculation."""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb


def leading(rows, cols):
    pairs = {}
    for r, c in product(rows, cols):
        pairs.setdefault((3*r+c) % 11, []).append((r, c))
    used_r, used_c, exponents = set(), set(), []
    for k in range(11):
        edges = [(r, c) for r, c in pairs.get(k, ()) if r not in used_r and c not in used_c]
        assert len(set(r for r, c in edges)) == len(set(c for r, c in edges)) == len(edges)
        used_r.update(r for r, c in edges)
        used_c.update(c for r, c in edges)
        exponents.append(len(edges))
    assert len(used_r) == len(used_c) == len(rows)
    return tuple(exponents)


def cyclic():
    cases = 0
    for h in range(1, 10):
        for rows in combinations(range(9), h):
            for cols in combinations(range(11), h):
                answer = leading(rows, cols)
                if h <= 3:
                    terms = Counter()
                    for perm in permutations(cols):
                        occurrences = Counter((3*r+c) % 11 for r, c in zip(rows, perm))
                        terms[tuple(occurrences[i] for i in range(11))] += 1
                    assert max(terms) == answer and terms[answer] == 1
                cases += 1
    assert cases == comb(20, 9)-1
    print("cyclic minors", cases, "all row and residue subsets, expansion cross-check to size 3")


def column_basis(matrix, prime):
    basis = {}
    for col in zip(*matrix):
        v = list(col)
        for i in sorted(basis):
            v = [(a-v[i]*b) % prime for a, b in zip(v, basis[i])]
        if any(v):
            k = next(i for i, a in enumerate(v) if a)
            basis[k] = [a*pow(v[k], -1, prime) % prime for a in v]
    return len(basis)


def small_field():
    p = 5
    seen = tight = 0
    for a, b, c, d in product(range(p), repeat=4):
        base = [[a, b], [c, d]]
        if column_basis(base, p) == 2:
            continue
        if column_basis([base[1]], p) < column_basis(base, p):
            continue
        for u in range(p):
            hit = [v for v in range(p) if column_basis([[a, b, v], [c, d, u]], p)
                   == column_basis(base, p)]
            assert len(hit) <= 1
            tight += int(len(hit) == 1)
            seen += 1
    print("F5 omitted slot cases", seen, "with a unique completion", tight)


def coordinates():
    def label(j):
        support = [i for i in range(256) if i % 11 < 3]
        return support[j % len(support)]
    coord = {label(j) for j in range(1024)}
    assert len(coord) == 72
    free = sorted(set(range(256))-coord)
    assert len({j % 11 for j in free}) == 8
    for b in range(24, 29):
        cells = [[divmod(256*r+k-16768, 11) for k in range(256)]
                 for r in range(8*b-124, 8*b-115)]
        labels = Counter(label(j) for j in {j for row in cells for j, _ in row})
        assert min(labels.values()) >= 2
        for omit in (None, *free):
            S = [k for k in free if k != omit]
            distinct = {(label(row[k][0]), row[k][1]) for row in cells for k in S}
            assert len(distinct) > 9*8
            for k in S:
                assert len({row[k][1] for row in cells}) == 9
    print("72 repeated coordinates, only 8 free residues, tested every extra coordinate")

    active = set()
    for b in range(24, 29):
        for r in range(8*b-123, 8*b-119):
            active.update(j for j in range(1024)
                          if 256*r <= 16768+11*j and 16768+11*(j+1) <= 256*(r+1))
    for b in range(23, 29):
        rows = [[(256*r+k-16768)//11 for k in range(256)]
                for r in range(8*b-124, 8*b-115)]
        live = [row for row in rows if set(row) & active]
        if b == 23:
            assert not live
            continue
        assert len(live) == 4
        clean = [j for j in range(1, 256) if all(row[j] in active for row in live)]
        assert len({k % 11 for k in clean}) == 11
        assert min(len({k % 11 for k in clean if k != i}) for i in clean) == 11
    print("sparse root", len(active), "of 1024 active, one common coordinate, four live rows per late window")


if __name__ == "__main__":
    small_field()
    coordinates()
    cyclic()
