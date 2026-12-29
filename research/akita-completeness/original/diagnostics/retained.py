from collections import Counter
from fractions import Fraction as Q
from itertools import pairwise, product

DRAW = range(4)
TABLES = list(product(DRAW, repeat=3))
STAGES = range(3)
STATES = range(5)
SETUPS = (0, 1)


def step(u, x, a):
    return (x + 2 * a + u) % 5


def first(x, table):
    return next((a for a in table if a < x), None)


def enumerate_history(x0):
    counts = Counter()
    visited = [Counter() for _ in STAGES]
    for u in SETUPS:
        for tables in product(TABLES, repeat=3):
            x = x0
            for i, t in enumerate(tables):
                visited[i][u, x] += 1
                a = first(x, t)
                if a is None:
                    counts[i] += 1
                    break
                x = step(u, x, a)
            else:
                counts[3] += 1
    size = len(SETUPS) * len(TABLES) ** 3
    assert sum(counts.values()) == size
    return [Q(counts[i], size) for i in range(4)], [
        {k: Q(v, size) for k, v in h.items()} for h in visited
    ]


def weights(p, n, k):
    miss = (1 - p) ** n
    full = (1 - miss) / p if p else Q(n)
    keep = min(k, full)
    loss = max(0, 1 - miss - k * p)
    assert miss + loss + keep * p == 1
    assert miss + loss == max(miss, 1 - k * p)
    return miss, full, keep, loss


def kernel(x0, k, refresh=False):
    live = {(u, x0): Q(1, 2) for u in SETUPS}
    paths, failed, lost = [], [], []
    for _ in STAGES:
        paths.append(live)
        dead = leak = Q(0)
        advanced = Counter()
        for (u, x), mass in live.items():
            miss, _, keep, loss = weights(Q(x, 4), 3, k)
            dead += mass * miss
            leak += mass * loss
            for a in range(x):
                for v in SETUPS if refresh else [u]:
                    advanced[v, step(u, x, a)] += mass * keep / (8 if refresh else 4)
        assert sum(live.values()) == dead + leak + sum(advanced.values())
        failed.append(dead)
        lost.append(leak)
        live = advanced
    return failed + [sum(live.values())], lost, paths


def backward(stage, u, x, target):
    miss, full, _, _ = weights(Q(x, 4), 3, 3)
    if stage == target:
        return miss if stage < 3 else 1
    return (
        full * sum(backward(stage + 1, u, step(u, x, a), target) for a in range(x)) / 4
    )


def slabs(law, cuts, value):
    return sum(law.values()) * value(cuts[-1]) + sum(
        (value(l) - value(h)) * sum(w for (_, x), w in law.items() if Q(x, 4) < h)
        for l, h in pairwise(cuts)
    )


def tight(k):
    for x in STATES:
        p = Q(x, 4)
        miss, full, _, loss = weights(p, 3, k)
        first_counts = Counter(first(x, t) for t in TABLES)
        assert Q(first_counts[None], 64) == miss
        extra = []
        for test in product([0, 1], repeat=4):
            z = Q(sum(test[:x]), 4)
            conditional = Q(sum(first_counts[a] * test[a] for a in DRAW), 64)
            assert conditional == full * z
            extra.append(conditional - k * z)
        assert max(extra) == loss


def small():
    cuts = [Q(x, 4) for x in STATES]
    caps = [Q(0), Q(1), Q(3, 2), Q(2), Q(5, 2), Q(3)]
    for k in caps:
        tight(k)
    for x0 in STATES:
        actual, laws = enumerate_history(x0)
        fresh, _, _ = kernel(x0, 3, True)
        assert kernel(x0, 3) == (actual, [0] * 3, laws)
        costs = [sum(backward(0, u, x0, i) for u in SETUPS) / 2 for i in range(4)]
        assert actual == costs
        for i, law in enumerate(laws):

            def fail(p):
                return (1 - p) ** 3

            assert actual[i] == slabs(law, cuts, fail)
            assert actual[i] <= slabs(law, cuts[::2], fail)
        for k in caps:
            retained, leak, _ = kernel(x0, k)
            assert retained[3] <= actual[3]
            assert sum(actual[:3]) <= sum(retained[:3]) + sum(leak) == 1 - retained[3]
            for i in STAGES:
                assert retained[i] <= actual[i] <= retained[i] + sum(leak[:i])
        kept, loss, _ = kernel(x0, 2)
        print(
            "x",
            x0,
            "failed",
            *actual[:3],
            "total",
            1 - actual[3],
            "fresh setup",
            1 - fresh[3],
            "cap 2",
            1 - kept[3],
            "stage bounds",
            sum(kept[:3]) + sum((2 - i) * loss[i] for i in STAGES),
        )
        if x0 == 1:
            assert sum(loss) > 0 and fresh != actual


def stock():
    n = 4096
    one = Q(1, 2**136)
    tiny = Q(1, 2**149)
    a = Q(1, 40)
    eps = (1 - a) ** n
    assert eps <= tiny
    third = Q("2.5792") * one / Q(".992") + tiny
    fourth = Q("72.5") * one + tiny
    total = 3 * tiny + 4 * third + 3 * fourth + 8 * one + 20 * one + tiny
    assert total / one == Q("255.9") + Q(11, 8192) < 256
    for t in ["0", ".005", ".01", ".02", ".023", ".024", ".0249", ".025", ".03"]:
        p = Q(t)
        miss, full, _, loss = weights(p, n, 40)
        shortfall = max(0, 1 - 40 * p)
        assert miss + loss <= shortfall + eps
        b = (miss.denominator // miss.numerator).bit_length() - 1
        assert Q(1, 2 ** (b + 1)) < miss <= Q(1, 2**b)
        print(
            t,
            "retry bits",
            b,
            "weight (millionths, up)",
            -(-full * 10**6 // 1),
            "shortfall",
            shortfall,
        )
    miss, _, _, loss = weights(Q(".024"), n, 40)
    assert miss < Q(1, 2**143)
    assert Q(39, 1000) < loss < Q(1, 25)
    assert Q(1, 2**133) > one and Q(1, 2**133) * (loss + miss) < third
    assert Q(1, 2**128) * miss < one and Q(1, 2**128) * loss > third
    print("stock allocation in 2^-136 units", total / one)


if __name__ == "__main__":
    small()
    stock()
