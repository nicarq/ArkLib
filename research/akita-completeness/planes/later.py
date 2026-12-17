from collections import Counter
from fractions import Fraction as F
from itertools import product
from functools import cache

from root import rank, Q
from addresses import band, b_support, list_risk, TRANSFER, tail


def basis(vectors, q):
    rows = {}
    for v in vectors:
        for i in sorted(rows):
            if v[i]:
                v = tuple((x-v[i]*y) % q for x, y in zip(v, rows[i], strict=True))
        if not any(v):
            continue
        i = next(i for i, x in enumerate(v) if x)
        v = tuple((t*pow(v[i], -1, q)) % q for t in v)
        for j, other in list(rows.items()):
            if other[i]:
                rows[j] = tuple((x-other[i]*y) % q for x, y in zip(other, v, strict=True))
        rows[i] = v
    return tuple(rows[j] for j in sorted(rows))


def exhaustive(q, n):
    vectors = tuple(product(range(q), repeat=n))
    covectors = tuple(product(range(q), repeat=2*n-1))

    @cache
    def image(y):
        return basis([y[i:i+n] for i in range(n)], q)

    @cache
    def span(rows):
        return frozenset(tuple(sum(a*v[i] for a, v in zip(coeff, rows, strict=True)) % q
                               for i in range(n)) for coeff in product(range(q), repeat=len(rows)))

    def apply(y, x):
        return tuple(sum(x[j]*y[i+j] for j in range(n)) % q for i in range(n))

    counts = Counter()
    for u, v in product(covectors, repeat=2):
        counts[basis(image(u)+image(v), q)] += 1
    assert sum(counts.values()) == q**(2*(2*n-1))
    by_rank = Counter()
    for r in range(n+1):
        by_rank[r] = sum(m for rows, m in counts.items() if len(rows) == r)
        if r < n:
            assert by_rank[r] <= sum(q**i for i in range(r+1))*q**(2*r)
        for rows in counts:
            if len(rows) != r:
                continue
            allowed = span(rows)
            for e in [vectors[:1], vectors[:q], vectors, vectors[1::3]]:
                options = {tuple(apply(y, x) for x in e) for y in covectors}
                assert sum(all(z in allowed for z in seq) for seq in options) <= q**(2*r)
    print("prime", q, "width", n, "pairs by joint rank", list(by_rank.values()))


def placements():
    assert Q == 2**32-99
    late = (74, 75, 76)
    addresses = {11*s+j for s in late for j in range(11)}
    assert min(addresses) >= 640 and max(addresses) < 1408
    for s in late:
        for c in range(8):
            for j in range(11):
                assert 88*s+11*c+j == 11*(8*s+c)+j
                assert (88*s+11*c+j)//8 in addresses
    for zero_opening in (False, True):
        chosen = late[:2] if zero_opening else late
        removed = {8*s+c for s in chosen for c in range(8)} if zero_opening else set()
        matrix = {}
        for i in range(1024):
            g, s = divmod(i, 128)
            if i in removed:
                matrix[i] = {}
            elif s < 56:
                row = {38: 61+2*(g%2), **{228+j: 1 for j in range(6)}}
                if g >= 2:
                    row[227+min(g, 6)] += 1
                matrix[i] = row
            else:
                matrix[i] = {1408+8*(s-56)+g: 1}
        support = set().union(*matrix.values())
        assert support.isdisjoint(addresses) and max(support) < 2560
        for i in removed:
            assert not matrix[i]
        keys = [next(iter(matrix[128*g+s])) for g in range(8) for s in chosen]
        assert len(set(keys)) == len(chosen)*8
        for a in range(10):
            for j in band(a, 0):
                s = j//11
                assert j not in support
                rows = [matrix[g*128+s] for g in range(8)]
                assert rank([[v[t] for t in [38, *range(228, 234)]] for v in rows]) == 7
                assert all(j in b_support(g*128+s) for g in range(8))
                for later in range(640, 1408):
                    if later%11 == j%11:
                        assert any(rows[g] != matrix[g*128+later//11] for g in range(8))
        print("independent earlier images", len(keys), "zero opening rows", len(removed),
              "full local rank and no matching addresses")


def budget():
    small = list_risk(1, 0, 511, 256, 0)
    moment = tail(10, 427000, 207, 95)
    for chunks, extra, bits in ((16, 0, 222), (24, 511, 414)):
        penalty = 2 if extra else 0
        gap = chunks-9-penalty
        cost = F(2, Q**gap-1)+F(1, Q**(256*chunks-8*511-extra))
        assert cost < F(1, 2**bits)
        fail = F(1, 2**128)+cost+10*small
        assert fail < F(1, 2**78)
        assert F(1, 2**90)+TRANSFER*(fail+moment) < F(1, 2**89)
        print(chunks, "chunks, compression exception below 2^-"+str(bits))


if __name__ == "__main__":
    exhaustive(2, 2)
    exhaustive(3, 3)
    placements()
    budget()
