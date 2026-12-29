from fractions import Fraction as Q
from itertools import combinations
from math import comb

from capacity import allowed
from lane import lane
from pairgap import census, source
from sharpen import covered

assert __debug__

q = 2**32 - 99
D = 2048
rho = Q(2**32, q)


def paid(G, h):
    seen = set()
    for c in lane(G, h):
        c[29] = set()
        key = tuple(sorted(b for b, v in c.items() if v))
        if key not in seen:
            seen.add(key)
            assert all(v <= {h} for v in c.values())
            yield c


def check(G):
    raw, bits = source(G)
    raw = raw | bits
    assert not any(c in raw for c in range(216, 224))
    assert (109 - 110 * 3 // 4) * 128 // 16 == 216
    assert 216 + 128 // 16 == 224
    assert 109 * 32 // 16 == 218
    assert 27 * 16 == 432 and 43 * 16 == 688
    forbidden = {6, 7, 14, 15}
    free = [i for i in range(16) if i not in forbidden]
    assert len(free) == 12
    assert all((8 * i + 6 + j) % 16 in forbidden for i in range(32) for j in range(2))
    assert 256 * 32 == 4 * D
    assert 128 * 32 == 2 * D
    m = set(range(4, 12)) - raw
    assert len(m) == 8 or len(m) == 3 and set(range(32, 43)) - raw
    u = set(range(68, 76)) - raw
    assert len(u) >= 2 or G == (1018, 1019) and not set(range(91, 107)) & raw
    assert 128 * D + 256 * 11 + D * 11 <= 141 * D
    assert 128 * D + 8 * 256 * 11 + D * 11 >= 150 * D
    assert not set(range(196, 204)) & raw


def cost():
    mask = Q(comb(80, 31) + comb(64, 31), 2**98)
    rank = 11 * 769 - 2048
    middle = q**256 * Q(8 ** (11 * D - rank), q**D)
    assert middle < Q(1, 2**8000)
    B = Q(q**256 * 2**8192, q**D) + Q(16 * 2 ** (30 * 256), q**256)
    T = 8 * Q(2**20, q) ** 256
    big = Q(2**4096 * 2**8192, 2**16384)
    partial = Q(2**4096 * 2 ** (4 * 128 * 32 + 12 * 512), 2 ** (8 * 12 * 512))
    mixed = Q(2 ** (4096 + 512), 2 ** (3 * 12 * 512))
    binary = Q(2 ** (4096 + 512), q**256)
    center = Q(2**4096, q**256)
    return (
        mask + middle + B + T + rho**D * (9 * big + partial + mixed) + binary + center
    )


def fixed_lists(G, h):
    possibilities = {(), (6,)}
    possibilities.update({(9, 15)} if not h else {(9,), (15,)})
    active = {b for b, v in enumerate(census(G, True)[0]) if v}
    if 4 in active and 4 not in covered(G):
        assert 1022 in G
        assert {i // 16 for i in census(G, True)[0][4]} == {62, 63}
        possibilities.add((4,))
    assert {
        tuple(sorted(b for b, v in c.items() if v)) for c in paid(G, h)
    } == possibilities
    for B in sorted(possibilities):
        yield {b: ({h} if b in B else set()) for b in active}


def replay():
    assert cost() < Q(46, 10**9)
    worst = [0] * 10
    for G in combinations(allowed(0), 2):
        check(G)
        for h in range(10):
            for c in fixed_lists(G, h):
                assert not c[29]
                worst[h] = max(worst[h], sum(len(v) for v in c.values()))
    assert max(worst) <= 2
    print(worst)


if __name__ == "__main__":
    replay()
