from collections import Counter, defaultdict
from functools import cache

from capacities import layout, need
from edge_shift import strengthened

CASES = {6: (9, 55, 3041, 832), 8: (10, 50, 2800, 608)}


def verify_layout(block):
    first = (64 * block + 2) // 3
    J, counts, _, _ = layout(block)
    assert J == 21
    by_row = defaultdict(list)
    for i in range(1024):
        start = 16768 + 11 * i
        hits = [k for k in range(11) if first <= (start + k) % 256 < first + J]
        if not hits:
            continue
        row = (start + hits[0]) // 256
        assert (start + hits[-1]) // 256 == row
        inside = [sum((11 * g + t) // 8 in hits for t in range(11)) for g in range(8)]
        assert sum(x == 11 for x in inside) == 8 * len(hits) // 11
        by_row[row].append((start - row * 256 - first, inside))
    types = Counter()
    grouped = []
    savings = {}
    for values in by_row.values():
        full = [a for a, x in values if x == [11] * 8]
        assert len(full) == 1
        a = full[0]
        types[a] += 1
        grouped.append(sum(x.count(11) for _, x in values))
        costs = []
        for j, x in values:
            if j == a:
                continue
            words = [min(n, 10) for n in x for _ in range(32)]
            costs.append(min(sum(words[:128]), sum(words[128:])))
        worst = max(costs)
        assert savings.setdefault(a, worst) == worst
    assert types == Counter({a: 4 for a in range(11)})
    assert sorted(grouped) == sorted(counts)
    return [savings[i] for i in range(11)]


def projection(block, delta, g):
    assert g <= 224 * 21
    for drop in range(22):
        t = 64 - drop
        z = 256 * t + 128 * delta
        if block == 6:
            lost = z + 11 * t + (32768 - z) // 128 + 320
        else:
            assert block == 8
            lost = z + 8 * t + 8 * 304
        assert 8 * 256 * (21 - drop) - lost >= 8 * (g - 224 * drop)


def chains(x, y):
    return sum(min(11, x + y - 1 - 2 * j) for j in range(min(x, y)))


def full(t, g):
    q, r = divmod(g, 224)
    return (224 - r) * chains(q, t) + r * chains(q + 1, t) - 256 * t


def certificate(block):
    delta, bits, g, w = CASES[block]
    projection(block, delta, g)
    costs = verify_layout(block)
    print("block, second half costs", block, *costs)
    v = sorted(max(1280 - w, 1280 + u - 2 * w) for u in costs)
    assert min(v) >= 0
    expenses = [full(t, g) - 2 * w * t + sum(v[t:]) for t in range(12)]
    peak = 4 * max(expenses)
    _, h, _, d = layout(block)
    base = min(h)
    extra = 32 * sum(x - base for x in h)
    prices = [
        min(2 * w + 1280, max(0, g - 32 * base - need(n, bits))) for n in range(1, 45)
    ]
    credit = sum(prices)
    charged = 8 * delta * w + 10 * d + extra + peak
    print("envelope by number of fixed labels", *expenses)
    print(
        "block, deficit, dimension, bits, weight, credit, expense, room",
        block,
        delta,
        g,
        bits,
        w,
        credit,
        charged,
        credit - charged,
    )
    assert credit > charged


@cache
def target(block, delta, index):
    if delta == 10 and block in (6, 9) and index <= 2:
        return 0
    for bits in (143, 85, 65):
        if strengthened(block, delta, False, bits, index)[0] > 0:
            return bits
    cap, bits, _, _ = CASES[block]
    assert delta == cap and index <= 2
    return bits


def main():
    for block in CASES:
        certificate(block)
    checked = 0
    for block in range(12):
        for delta in range(11):
            bits = [target(block, delta, j) for j in range(1, 11)]
            if min(bits) < 143:
                print("response", block, delta, *bits)
            assert bits == sorted(bits)
            checked += len(bits)
    print("cases with an exponent or a column charge", checked)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
