from collections import Counter
from functools import cache
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import csv


@cache
def row(n):
    if n == 0:
        return (1,)
    prev = row(n-1)
    return (1, *(x+y for x, y in zip(prev, prev[1:])), 1)


@cache
def partial(n):
    out = [0]
    for c in row(n):
        out.append(out[-1]+c)
    return out


def count_center(a, b):
    acc = partial(b)
    result = 0
    for i, count in enumerate(row(a)):
        d = 2*i-a-2*b
        stop = min(b+1, (31-d)//4+1)
        first = max(0, -((32+d)//4))
        if stop > first:
            result += count*(acc[stop]-acc[first])
    return result


def table():
    for n in range(1025):
        assert sum(row(n)) == 2**n
    seen = [0]*1025
    with Path("boxes.tsv").open() as f:
        next(f)
        for cells in csv.reader(f, delimiter="\t"):
            a, b, c, d, num = map(int, cells)
            assert 0 <= a <= c <= 1024 and 0 <= b <= d <= 1024 and a+b <= 1024
            assert num == count_center(a, b)
            assert num*2331**c*1016**d*500 <= (533*2330**c*1015**d << (a+b))
            for i in range(a, c+1):
                size = min(1024-i, d)-b+1
                assert size >= 1
                mask = ((1 << size)-1) << b
                assert seen[i] & mask == 0
                seen[i] |= mask
    assert all(v == 2**(1025-i)-1 for i, v in enumerate(seen))
    print("separately counted and covered", sum(v.bit_count() for v in seen), "odd and even splits")
    for n, b in ((836, 22), (956, 26), (1016, 28)):
        for i in (n-1, n):
            left = (533**64 * (2330**31*1015**10)**i) << b
            right = 500**64 * (2331**31*1016**10)**i
            assert (left < right) == (i == n)


def rectangle(m, n):
    for t in range(min(m, n)+1):
        yield [(x, t) for x in range(m-t+1)]+[(m-t, y) for y in range(t+1, n+1)]


def chains(n):
    parts = [[0]]
    for j in range(n):
        parts = [[c[x]+(y << j) for x, y in line]
                 for c in parts for line in rectangle(len(c)-1, 1)]
    assert sorted(x for c in parts for x in c) == list(range(1 << n))
    for c in parts:
        assert c[0].bit_count()+c[-1].bit_count() == n
        assert all(x & y == x and (y-x).bit_count() == 1 for x, y in zip(c, c[1:]))
    return parts


def compare(weights):
    a = sum(w%2 for w in weights)
    b = len(weights)-a
    dist = {0: 1}
    for w in weights:
        expanded = Counter()
        for x, count in dist.items():
            expanded[x+w] += count
            expanded[x-w] += count
        dist = expanded
    peaks = [0]*64
    for x, count in dist.items():
        peaks[x%64] = max(peaks[x%64], count)
    assert sum(peaks) <= count_center(a, b)
    if max(weights) <= 2:
        assert sum(peaks) == count_center(a, b)


def controls():
    for i in range(10):
        chains(i)
    total = 0
    for m in range(42):
        for n in range(42):
            for parity in (0, 1):
                if parity > m:
                    continue
                for line in rectangle((m-parity)//2, n):
                    canonical = [2*(2*x+parity)-m+2*(2*y-n) for x, y in line]
                    assert abs(canonical[0]+canonical[-1]) <= 2
                    assert sum(-32 <= z < 32 for z in canonical) == min(16, len(line))
                    total += 1
    print("canonical parity chains checked", total)
    count = 0
    for n in range(1, 9):
        for w in combinations_with_replacement([1, 2, 3, 4, 7, 8, 16, 32], n):
            compare(w)
            count += 1
    for a, b in [(0, 17), (1, 16), (2, 16), (32, 1), (20, 40), (74, 83), (400, 184)]:
        compare([1]*a+[2]*b)
        compare([3]*a+[2]*b)
        count += 2
    assert count_center(0, 17) < 2**17 == count_center(17, 0)
    print("exact signed distributions, including unequal magnitudes", count)
    assert (0 % 8) == (8 % 8) and (0 % 64) != (8 % 64)
    assert (0 % 64) == (64 % 64)
    assert len({(3*i % 8, 5*i % 8) for i in range(0, 8, 2)}) == 4
    assert len({(2*i % 8, i % 8) for i in range(0, 8, 2)}) > len({2*i % 8 for i in range(0, 8, 2)})
    print("rank and residue counterchecks passed")


def upper():
    from upper import power
    count = [1]
    for _ in range(1024):
        zero = [0]*4
        a = [167*v for v in count]
        b = [485*v for v in count]
        c = [696*v for v in count]
        windows = zip(a+zero, [0]+b+zero[:3], [0, 0]+c+[0, 0], zero[:3]+b+[0], zero+a)
        count = list(map(sum, windows))
    assert count == power([167, 485, 696, 485, 167], 1024)
    missed = sum(v for k, v in enumerate(count) if not -292 <= k-2048 <= 219)
    assert 5155*sum(count) < 64*10**12*missed < 5156*sum(count)
    print("direct convolution matched all", len(count), "coefficients of the comparison law")


def ranks():
    for n, b, budget in ((728, 22, 29844), (781, 26, 32012)):
        upper = n
        result = 0
        for d in range(1, 2049):
            def sufficient(t):
                return ((4*comb(t, t//2))**d << b) <= 1 << (t*d)
            while upper > 2 and sufficient(upper-2 if upper%2 == 0 else upper-1):
                upper -= 2 if upper%2 == 0 else 1
            result += upper
        assert result == budget < 41*n
        print("reversed search over rank costs", n, budget)


if __name__ == "__main__":
    table()
    controls()
    upper()
    ranks()
