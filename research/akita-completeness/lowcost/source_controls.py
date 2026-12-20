from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb, prod

from singlelow import Q, T, colex_price, one_slot


def binary_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            bit = row & -row
            if bit not in pivots:
                pivots[bit] = row
                break
            row ^= pivots[bit]
    return len(pivots)


def support():
    def shifts(word, n):
        mask = (1 << 128) - 1
        return [((word << k) & mask) | (word >> (128 - k)) for k in range(n)]

    assert min(binary_rank(shifts(w, 121)) for w in range(1, 256)) == 121
    assert binary_rank(shifts(255, 122)) == 121


def direct_colex(values, k, count):
    if not count:
        return 0
    if not k:
        assert count == 1
        return 1
    if len(values) == k:
        assert count == 1
        return prod(values)
    n = len(values)
    table = [[0] * (k + 1) for _ in range(n + 1)]
    table[0][0] = 1
    for i, x in enumerate(values, 1):
        table[i][0] = 1
        for j in range(1, min(k, i) + 1):
            table[i][j] = table[i - 1][j] + table[i - 1][j - 1] * x
    total = 0
    weight = 1
    while k:
        without = comb(n - 1, k)
        if count >= without:
            total += weight * table[n - 1][k]
            count -= without
            if not count:
                break
            weight *= values[n - 1]
            k -= 1
        n -= 1
    return total + weight * count


def supports():
    values = (100,) * 7 + (90,) * 16 + (63,) * 105
    direct = F(direct_colex(values, 31, 2**98), 100**31 * 2**98)
    assert direct == colex_price(tuple(F(x, 100) for x in values))
    assert T * F(2**32, Q) ** 512 * direct == one_slot()
    assert direct_colex(tuple(reversed(values)), 31, 2**98) < direct_colex(
        values, 31, 2**98
    )
    test = sorted(combinations(range(6), 3), key=lambda v: tuple(reversed(v)))
    ref = [9, 8, 7, 6, 5, 4]
    for k in range(1, len(test) + 1):
        expected = direct_colex(ref, 3, k)
        for data in permutations(ref):
            x = sum(prod(data[i] for i in comb0) for comb0 in test[:k])
            assert x <= expected
            assert x == direct_colex(data, 3, k)
    print(
        "colex dynamic program and all colex prefixes on six sites agree, scaled by 1e6",
        float(direct * 10**6),
    )
    for top in range(8):
        mask = ((1 << 16) - 1) << (top * 16)
        kept = [
            s
            for s in range(128)
            if all(not (mask >> ((s + t) % 128) & 1) for t in range(8))
        ]
        weak = [s for s in range(128) if mask >> s & 1]
        assert len(kept) == 105 and len(weak) == 16 and not set(kept) & set(weak)
        for w in range(1, 256):
            assert (
                binary_rank(
                    [
                        sum(((w >> t) & 1) << ((s + t) % 128) for t in range(8))
                        for s in kept
                    ]
                )
                == 105
            )
        for j, s in enumerate(weak):
            assert not {(s + t) % 128 for t in range(8)} & set(weak[:j])
    print(
        "all 2040 lane and top patterns retain 105 independent shifts and 16 ordered weak sites"
    )


if __name__ == "__main__":
    support()
    supports()
