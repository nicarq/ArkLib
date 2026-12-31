from fractions import Fraction as _F
from itertools import combinations as _choose
from math import prod as _prod

import numpy as np
from scipy.optimize import linprog as _linprog

from law import _hi, _lo, _panel, _record, _signs


def _mask(bits):
    return int.from_bytes(np.packbits(bits, bitorder="little").tobytes(), "little")


def _forest(m, pairs):
    labels = list(range(m))
    saved = 0
    for w, i, j in sorted(pairs, reverse=True):
        a, b = labels[i], labels[j]
        if a != b:
            labels = [a if l == b else l for l in labels]
            saved += w
    return saved


def _two_parents(e):
    m = len(e)
    cost = np.full((m, 1 << m), max(map(int.bit_count, e)), dtype=np.int64)
    for i, x in enumerate(e):
        cost[i, 0] = x.bit_count()
        for j, y in enumerate(e):
            if i == j:
                continue
            for k in range(j + 1):
                if k != i:
                    cost[i, (1 << j) | (1 << k)] = (x & ~y & ~e[k]).bit_count()
    for bit in range(m):
        low, high = cost.reshape(-1, 2, 1 << bit).transpose(1, 0, 2)
        np.minimum(low, high, out=high)
    sets = np.arange(1 << m)
    size = np.array([s.bit_count() for s in range(1 << m)])
    dp = np.zeros_like(sets)
    for k in range(1, m + 1):
        layer = sets[size == k]
        row, i = np.nonzero(layer[:, None] & (1 << np.arange(m)))
        prev = layer[row] ^ (1 << i)
        dp[layer] = (dp[prev] + cost[i, prev]).reshape(-1, k).min(axis=1)
    return int(dp[-1])


def _packing(events):
    used = saved = 0
    for e in sorted(events, key=int.bit_count, reverse=True):
        if not e & used:
            used |= e
            saved += e.bit_count()
    return saved


def _cut(e):
    k = len(e) // 2
    if not k:
        return e[0].bit_count()
    a, b = e[:k], e[k:]
    return _cut(a) + _cut(b) - _packing(x & y for x in a for y in b)


def _shearer(a, counts, n):
    active = [i for i, c in enumerate(counts) if c]
    meets = (a[active] != 0).astype(int)
    edges = [_mask(row) for row in meets @ meets.T > 0]
    q = [1]
    for s in range(1, 1 << len(active)):
        i = s.bit_length() - 1
        t = s ^ (1 << i)
        u = t & ~edges[i]
        q.append(n * q[t] - counts[active[i]] * q[u] * n ** (t ^ u).bit_count())
        if q[-1] <= 0:
            return n
    return n - _F(n * q[-1], n ** len(active))


def _oriented(a, y, n):
    tails = np.column_stack((y > _hi, y < _lo))
    vectors = np.sign(np.vstack((a, -a)))
    p = [_F(int(c), n) for c in tails.sum(axis=0)]
    groups = []
    neighbors = []
    harris = _F(0)
    for i, v in enumerate(vectors):
        conflicts = set(np.flatnonzero((v * vectors < 0).any(axis=1)))
        neighbors.append(conflicts)
        for g in groups:
            if g.isdisjoint(conflicts):
                g.add(i)
                break
        else:
            groups.append({i})
        harris += p[i] * (1 - max((p[j] for j in range(i) if j not in conflicts), default=0))
    grouped = sum(1 - _prod(1 - p[i] for i in g) for g in groups)
    x = [2 * t for t in p]
    ok = all(t < 1 for t in x) and all(
        t <= x[i] * _prod(1 - x[j] for j in neighbors[i]) for i, t in enumerate(p)
    )
    local = 1 - _prod(1 - t for t in x) if ok else 1
    return n * grouped, n * local, n * harris


def _inclusion(e):
    terms = {}
    for x in e:
        updates = [(x & y, -w) for y, w in terms.items()] + [(x, 1)]
        for y, w in updates:
            if y:
                terms[y] = terms.get(y, 0) + w
                if not terms[y]:
                    del terms[y]
    return sum(x.bit_count() * w for x, w in terms.items())


def _cover(e, c):
    paid = covered = 0
    while True:
        gain, i = max((_F((x & ~covered).bit_count(), c[i] or 1), i) for i, x in enumerate(e))
        if not gain:
            return paid
        paid += c[i]
        covered |= e[i]


def _syndrome(patterns, bad):
    checks = [1 << i for i in range(bad.shape[1])]
    for i in reversed(range(len(checks))):
        for j in range(i):
            trial = checks[:i] + checks[i + 1:]
            trial[j] ^= checks[i]
            if all(any((s & t).bit_count() % 2 for t in trial) for s in patterns):
                checks = trial
                break
    matrix = np.array([[(t >> i) & 1 for t in checks] for i in range(bad.shape[1])])
    parity = (bad @ matrix) % 2
    return int(np.count_nonzero(parity.any(axis=1)))


def _signed(patterns, c, pairs):
    if not patterns:
        return 0
    rows = np.array([[(s >> i) & 1 for i in range(len(c))] for s in patterns])
    rows = np.column_stack([rows] + [rows[:, i] * rows[:, j] for _, i, j in pairs])
    c = c + [w for w, _, _ in pairs]
    lp = _linprog(c, A_ub=-rows, b_ub=-np.ones(len(rows)), bounds=(-4, 4))
    assert lp.success
    w = np.rint(lp.x * 10**6).astype(np.int64)
    d = int((rows @ w).min())
    assert d > 0
    return _F(int(w @ c), d)


def _costs(a, y, bad):
    n, m = bad.shape
    e = [_mask(row) for row in bad.T]
    c = [x.bit_count() for x in e]
    v = range(m)
    pairs = [((e[i] & e[j]).bit_count(), i, j) for i, j in _choose(v, 2)]
    total = sum(c)
    yield total
    yield total - _forest(m, pairs)
    yield _two_parents(e)
    odd = total - sum(w for w, _, _ in pairs)
    reduced = odd
    for i, j, k in _choose(v, 3):
        t = e[i] & e[j] & e[k]
        odd += t.bit_count()
        if all(t & ~x for x in e[:i]):
            reduced += t.bit_count()
    yield odd
    yield reduced
    adj = [{j for j in v if x & e[j]} for x in e]
    yield total - sum(_F(2*w, len(adj[i] & adj[j])) for w, i, j in pairs if w)
    yield total - sum(_packing(x & z for z in e[:i]) for i, x in enumerate(e))
    yield _cut(e)
    neighbors = [sorted((j for j in v if j != i), key=lambda j: (e[i] & e[j]).bit_count(),
                        reverse=True)[:4] for i in v]
    local = 0
    for i in v:
        hist = np.bincount(bad[bad[:, i]][:, neighbors[i]].sum(axis=1))
        local += sum(_F(int(f), d + 1) for d, f in enumerate(hist))
    yield local
    yield _shearer(a, c, n)
    grouped, lopsided, conditional = _oriented(a, y, n)
    yield grouped
    yield n * (1 - _prod(1 - _F(x, n) for x in c))
    yield lopsided
    yield _inclusion(e)
    counts = bad.sum(axis=1)
    yield sum(_F(x, int(counts[bad[:, i]].min())) for i, x in enumerate(c) if x)
    yield _cover(e, c)
    patterns = sorted(set(map(_mask, bad)) - {0})
    yield _syndrome(patterns, bad)
    yield _signed(patterns, c, pairs)
    all_hits = (1 << n) - 1
    for x in e:
        all_hits &= x
    yield sum((x & ~e[i-1]).bit_count() for i, x in enumerate(e)) + all_hits.bit_count()
    support = [_mask(row != 0) for row in a]
    price = _F(0)
    for i in v:
        used = support[i]
        term = _F(c[i])
        for j in sorted(range(i), key=c.__getitem__, reverse=True):
            if not used & support[j]:
                used |= support[j]
                term *= 1 - _F(c[j], n)
        price += term
    yield price
    p = a.shape[1] // 2
    partial = _signs()[:1 << p, -p:] @ a[:, :p].T
    rem = np.abs(a[:, p:]).sum(axis=1)
    yield int(np.any((partial + rem > _hi) | (partial - rem < _lo), axis=1).sum()) * (n >> p)
    yield conditional


_methods = [
    ("Boole", "site counts", "high simultaneous occupancy"),
    ("Maximum overlap forest", "pair counts", "needs certified pair lower bounds"),
    ("Optimal two predecessors", "marginals, pairs and triples", "order DP uses m times 2^m entries"),
    ("Third Bonferroni sum", "all triples and lower orders", "error grows cubically in occupancy"),
    ("Implied triple cancellation", "triple and fourth-order containments", "needs exact implication"),
    ("Common neighbor discount", "pair counts and overlap graph", "loose when graph is dense"),
    ("Disjoint predecessor intersections", "ordered pairs and triple zeros", "few disjoint overlaps"),
    ("Binary cut packing", "pair counts and four-site disjointness", "dense cuts have few disjoint witnesses"),
    ("Random local minima", "four nearest neighbors and local hit histogram", "many local minima on large graphs"),
    ("Shearer recurrence", "sign supports and site counts", "exponential and needs positive subset polynomials"),
    ("Harris sign classes", "one-sided counts and coefficient signs", "many incompatible directions"),
    ("Marginal pass product", "site counts", "shared signs invalidate product"),
    ("Lopsided local lemma", "opposing sign graph and one-sided counts", "doubling charges fails on dense conflicts"),
    ("Merged inclusion exclusion", "distinct intersections with equality oracle", "full incidence and exponential terms"),
    ("Minimum companion counts", "least occupancy during each hit", "singletons force full charges"),
    ("Weighted event cover", "frequencies of nonempty hit patterns", "requires support oracle"),
    ("Parity compression", "support and parity check distribution", "zero separation needs all possible patterns"),
    ("Signed pair prices", "support and pair counts", "unseen patterns invalidate constraints"),
    ("Circular runs", "adjacent pairs and all-hit count", "separated runs overcount"),
    ("Independent predecessor products", "supports and site counts", "needs disjoint signs"),
    ("Projected violation cylinders", "prefix values and residual row norms", "existential projection loses dense rows"),
    ("Harris predecessor discount", "one-sided marginals and signs", "few compatible predecessors"),
]


def _main():
    truth = []
    results = [[] for _ in _methods]
    for a in _panel().values():
        y = _signs() @ a.T
        bad = (y < _lo) | (y > _hi)
        truth.append(int(((y >= _lo) & (y <= _hi)).all(axis=1).sum()))
        for row, cost in zip(results, _costs(a, y, bad), strict=True):
            assert cost >= 0
            row.append(len(y) - int(cost))
    assert truth and len(results) == 22
    assert all(t >= f for t, f in zip(results[2], results[1], strict=True))
    for i, ((name, inputs, obstacle), row) in enumerate(zip(_methods, results, strict=True), 1):
        failed = [k for k, (p, t) in enumerate(zip(row, truth, strict=True)) if p > t]
        status = "refuted" if i == 12 else "exact" if i in (14, 17) else "bound"
        assert bool(failed) == (status == "refuted"), (name, failed)
        assert status != "exact" or row == truth
        result = ",".join(str(max(0, p)) for p in row)
        _record(f"b{i:02}", name, inputs, status, result + " vs " + ",".join(map(str, truth)), obstacle)


if __name__ == "__main__":
    _main()
