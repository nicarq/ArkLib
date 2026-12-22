from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations, product
from math import factorial, isqrt, prod

from colex import MU, largest, merge_price, pair_price, profile

SQUARE_PRECISION = 10**15


def upper_root(v):
    scaled = v * SQUARE_PRECISION**2
    k = isqrt(scaled.numerator // scaled.denominator)
    result = F(k + (k * k < scaled), SQUARE_PRECISION)
    assert result**2 >= v
    return result


def partitions(n):
    if not n:
        yield ()
        return
    for p in partitions(n - 1):
        for i in range(max(p, default=-1) + 2):
            yield p + (i,)


def canon(indices):
    seen = {}
    return tuple(seen.setdefault(i, len(seen)) for i in indices)


def refines(fine, coarse):
    return len(set(zip(fine, coarse))) == len(set(fine))


@cache
def patterns(n):
    ps = tuple(partitions(n))
    return [
        (r, l)
        for r in ps
        for l in ps
        if refines(l, r) and max(Counter(dict(zip(l, r)).values()).values()) <= 4
    ]


@cache
def edges(cycles):
    links = []
    s = 0
    for k in cycles:
        links.extend((s + i, s + (i + 1) % k) for i in range(k))
        s += k
    return tuple(links)


@cache
def events(cycles):
    allowed = [
        t
        for t in partitions(sum(cycles))
        if all(t[i] != t[j] for i, j in edges(cycles))
    ]
    allowed.sort(key=lambda t: -len(set(t)))
    return [(t, [u for u in allowed if u != t and refines(u, t)]) for t in allowed]


def frob_product_squared(k):
    return F(1, 2) ** k + (MU - F(1, 2)) ** k


def trace_cost(k):
    return upper_root(frob_product_squared(k // 2) * frob_product_squared((k + 1) // 2))


def direct_exponent(links, order):
    power = -len(links)
    for vertex in order:
        rest = [p for p in links if vertex not in p]
        degree = len(links) - len(rest)
        power += max(0, 2 - degree)
        links = rest
    return power


@cache
def contraction(cycles, t, fixed=()):
    mult = Counter(t)
    free = [i for i in mult if mult[i] >= 2 and i not in fixed]
    direct = []
    s = 0
    signed = unsigned = F(1)
    for k in cycles:
        sites = t[s : s + k]
        marked = [i for i, u in enumerate(sites) if mult[u] >= 2 or u in fixed]
        if marked:
            for i, j in zip(marked, marked[1:] + [marked[0] + k]):
                length = j - i
                if length == 1:
                    assert sites[i] != sites[j % k]
                    direct.append((sites[i], sites[j % k]))
                else:
                    signed *= upper_root(F(2) ** (2 - length)) / 32
                    unsigned /= 32
        else:
            signed *= trace_cost(k)
        s += k
    power = min(direct_exponent(direct, order) for order in permutations(free))
    direct_cost = upper_root(F(32) ** power)
    return signed * direct_cost, unsigned * direct_cost


def pairings(m):
    return prod(range(1, 2 * m, 2))


def coefficient(n, distinct, mult):
    return (
        4**n
        * prod(largest(d) for d in distinct.values())
        / prod(pairings(m) for m in mult.values())
    )


def score(cycles, r, l):
    original = Counter(r)
    delta = {}
    total = F(0)
    for t, refinements in events(cycles):
        if not refines(t, l):
            continue
        block = dict(zip(t, r))
        orbit = dict(zip(t, l))
        distinct = Counter(block.values())
        mult = Counter(t)
        w = coefficient(len(r), distinct, mult)
        delta[t] = w - sum(delta[u] for u in refinements)
        signed, unsigned = contraction(cycles, t)
        total += abs(delta[t]) * signed
        error = sum(profile(d)[1] for d in distinct.values())
        error += sum(
            merge_price(original[block[i]], distinct[block[i]], m)
            for i, m in mult.items()
        )
        total += w * error * unsigned
        for i, j in combinations(block, 2):
            if block[i] == block[j]:
                price = pair_price(distinct[block[i]], orbit[i] == orbit[j])
                total += w * price * contraction(cycles, t, (i, j))[1]
    return total


def reorder(p, order):
    return canon(p[i] for i in order)


def rotate(cycles):
    offset = 0
    order = []
    for k in cycles:
        order.extend(offset + (i + 1) % k for i in range(k))
        offset += k
    return order


def multiplicity(cycles):
    n = sum(cycles)
    return F(factorial(n), prod(factorial(v) for v in Counter(cycles).values())) * prod(
        F(2 ** (k - 1), k) for k in cycles
    )


@cache
def scores(cycles):
    n = sum(cycles)
    vals = {(r, l): score(cycles, r, l) for r, l in patterns(n)}
    rot = rotate(cycles)
    for (r, l), v in vals.items():
        assert vals[reorder(r, rot), reorder(l, rot)] == v
    print(
        "cycles",
        cycles,
        "pairings",
        multiplicity(cycles),
        "patterns",
        len(vals),
        "maximum",
        f"{float(max(vals.values())):.10f}",
    )
    return vals


def orientations(k):
    for order in permutations(range(k)):
        for flips in product((0, 1), repeat=k):
            yield tuple(2 * j + (i ^ f) for j, f in zip(order, flips) for i in (0, 1))


def even_total(choices):
    n = sum(choices[0])
    assert all(sum(c) == n and all(k % 2 == 0 for k in c) for c in choices)
    vals = {c: scores(c) for c in choices}
    pooled = {
        p: sum(vals[c][p] * multiplicity(c) for c in choices) / 2 ** (n // 2)
        for p in patterns(n)
    }
    orders = list(orientations(n // 2))
    assert len(set(orders)) == len(orders) == factorial(n // 2) * 2 ** (n // 2)
    grouped = {}
    for r, l in pooled:
        if (r, l) in grouped:
            continue
        group = [(reorder(r, t), reorder(l, t)) for t in orders]
        val = sum(pooled[p] for p in group) / len(orders)
        for p in group:
            grouped[p] = val
    assert set(grouped) == set(pooled)
    z = max(grouped.values())
    print(
        "even-cycle bound",
        n,
        f"{float(z):.10f}",
        "maximizer",
        max(grouped, key=grouped.get),
    )
    return z


def individual(cycles):
    return (
        multiplicity(cycles)
        * upper_root(F(1, 2 ** sum(cycles)))
        * max(scores(cycles).values())
    )


def main():
    v2 = even_total([(2,)])
    v3 = individual((3,))
    v4 = even_total([(4,), (2, 2)])
    v5 = individual((5,)) + individual((3, 2))
    v6 = even_total([(6,), (4, 2), (2, 2, 2)]) + individual((3, 3))
    for n, v in enumerate([v2, v3, v4, v5, v6], 2):
        print("moment", n, f"{float(v):.10f}", "root", f"{float(v) ** (1 / n):.10f}")
    assert v2 < F("0.960686") < F("0.98015") ** 2
    assert v3 < F("1.88333")
    assert v4 < F("8.3071") < F("1.69771") ** 4
    assert v5 < F("39.946")
    assert v6 < F("235.232") < F("2.48456") ** 6


if __name__ == "__main__":
    main()
