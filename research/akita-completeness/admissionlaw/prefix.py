"""A simultaneous L3 and L4 certificate independent of every earlier setup observation."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import ceil, comb

from encoding import convolve
from prices import ATTEMPTS, ROOT, price

RANKS = 2**98
LETTER = (2,)*48 + (1,)*32 + (0,)*48
GRID = 1 << 129
DIGIT = 224*(6*256+4)
SUFFIX = 192*224
COLUMN = 224*2*256
LIMIT = 24_314_375


def prefix(signs, k, count):
    assert 0 <= count <= comb(len(signs), k)
    result = Counter()
    left = count
    bound = len(signs)
    forced = Counter({0: 1})
    layers = 0
    for size in range(k, -1, -1):
        if not left:
            break
        while comb(bound, size) > left:
            bound -= 1
        ways = comb(bound, size)
        dp = [Counter() for _ in range(size+1)]
        dp[0][0] = 1
        for c in signs[:bound]:
            for s in range(size, 0, -1):
                for z, w in dp[s-1].items():
                    dp[s][z-c] += w
                    dp[s][z+c] += w
        layer = convolve(forced, dp[size])
        assert sum(layer.values()) == ways << k
        result.update(layer)
        layers += 1
        left -= ways
        if left:
            c = signs[bound]
            forced = convolve(forced, Counter([-c, c]))
    assert left == 0 and sum(result.values()) == count << k
    return result, layers


@cache
def column_law(m):
    if m == 0:
        return Counter({0: 1})
    if m == 1:
        law, layers = prefix(LETTER, 31, RANKS)
        assert layers == 30 and sum(law.values()) == GRID
        return law
    return convolve(column_law(m-1), column_law(1))


def hinge(m, edge, h):
    assert h < edge
    num = sum(w*max(8*z-h, 0) for z, w in column_law(m).items())
    return F(num, (edge-h) * GRID**m)


@cache
def failure(m):
    if not m:
        return F(0)
    return 128 * sum(min(hinge(m, t, h) for h in range(392, t, 8)) for t in [496, 529])


def maximum(m):
    overhead = 9*m*DIGIT + SUFFIX
    assert overhead <= LIMIT
    columns = (LIMIT-overhead)//COLUMN
    return columns, overhead + columns*COLUMN, columns*failure(min(m, 4))


def two_level(energy, rejected):
    assert energy <= LIMIT and rejected <= F(3, 5)
    p = price(energy)['pass_lower_1e12']
    assert 3**ATTEMPTS * 2**2000 < 5**ATTEMPTS
    assert (10**12-p)**ATTEMPTS * 2**170 < (10**12)**ATTEMPTS
    scaled = 10**12
    total = (ceil(scaled * rejected)**ATTEMPTS + (scaled-p)**ATTEMPTS)
    exponent = 0
    base = scaled**ATTEMPTS
    while total*2 < base:
        exponent += 1
        total *= 2
    assert exponent >= 170
    return exponent


def binary(m):
    assert 5904-192 == 11*512+80
    born = 224*max((((x+16)%32)-16)**2 + ((x+16)//32)**2 for x in range(-62, 63))
    assert born == 224*260
    start = 9*m*DIGIT + SUFFIX + 192*born
    n = (LIMIT-start)//(COLUMN-born)
    assert 0 <= n < 192
    return n, start+n*(COLUMN-born), n*failure(m)


def check_exchange():
    n, k = 7, 3
    supports = sorted(combinations(range(n), k), key=lambda a: sum(1 << i for i in a))
    for length in range(1, len(supports)+1):
        def brute(values):
            counts = Counter()
            for indices in supports[:length]:
                dist = Counter([0])
                for i in indices:
                    dist = convolve(dist, Counter([-values[i], values[i]]))
                counts.update(dist)
            return counts
        ordered = (2, 2, 1, 1, 0, 0, 0)
        baseline = brute(ordered)
        assert prefix(ordered, k, length)[0] == baseline
        for twos in combinations(range(n), 2):
            for ones in combinations([i for i in range(n) if i not in twos], 2):
                values = tuple(2*(i in twos)+(i in ones) for i in range(n))
                dist = brute(values)
                for h in range(6):
                    assert sum(max(x-h, 0)*m for x, m in dist.items()) <= sum(
                        max(x-h, 0)*m for x, m in baseline.items())
    print("35 prefixes on seven sites, all 210 arrangements and six hinges")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    assert (comb(128, 31) >> 98) == 1 and GRID == RANKS << 31
    assert "K = floor(log2 |S|)" in (ROOT/'refs/stream.rs').read_text()
    check_exchange()
    assert max(failure(j) for j in range(5)) == failure(4)
    assert all(failure(j) < failure(j+1) for j in range(4))
    assert all((((x+16)%32)-16)**2 + ((x+16)//32)**2 <= 512 for x in range(-528, 496))
    assert 12*512-5904 == 240 and 128*5904 == 755712
    print("rows columns energy L3_failure_up_ppb two_level_bits")
    for m in range(1, 8):
        width, energy, loss = maximum(m)
        print(m, width, energy, ceil(loss*10**9), two_level(energy, loss))
    print("rows_including_suffix other_columns_in_band energy L3_failure_up_ppb two_level_bits")
    for m in range(2, 5):
        width, energy, loss = binary(m)
        print(m, width, energy, ceil(loss*10**9), two_level(energy, loss))
    print("rows column_l1 energy two_level_bits")
    for m, mass in [(5, 15), (6, 13), (7, 8)]:
        energy = 9*m*DIGIT + SUFFIX + 512*62*mass**2
        assert mass <= 15
        print(m, mass, energy, two_level(energy, F(0)))
