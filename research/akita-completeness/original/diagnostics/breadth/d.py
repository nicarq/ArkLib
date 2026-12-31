from collections import Counter
from functools import cache
from itertools import product
from math import comb

import numpy as np

from law import _hi, _lo, _panel, _record, _signs

_methods = []
_pm = (-1, 1)


def _method(name, inputs, metric, limit):
    def _add(fn):
        _methods.append((fn, name, inputs, metric, limit))
        return fn
    return _add


def _classify(low, high):
    if (low > _hi).any() or (high < _lo).any():
        return 0
    if (low >= _lo).all() and (high <= _hi).all():
        return 1
    return None


@_method("Joint response distribution", "all column increments", "peak images",
         "injective images need a state per prefix")
def _hist(a):
    states = {tuple(np.zeros(len(a), dtype=int)): 1}
    for col in a.T:
        new = Counter()
        for x, n in states.items():
            for s in _pm:
                new[tuple(x+s*col)] += n
        states = new
    return sum(n for x, n in states.items() if _lo <= min(x) and max(x) <= _hi), len(states)


@_method("Binomial orbit sums", "equal columns up to sign", "orbit nodes",
         "distinct directions leave only singleton orbits")
def _orbit(a):
    groups = Counter(min(tuple(c), tuple(-c)) for c in a.T)
    nodes = 0

    def _visit(x, radius, rest):
        nonlocal nodes
        nodes += 1
        tag = _classify(x-radius, x+radius)
        if tag is not None:
            return tag << sum(m for _, m in rest)
        c, m = rest[-1]
        v = np.array(c)
        return sum(comb(m, k)*_visit(x+(2*k-m)*v, radius-m*abs(v), rest[:-1])
                   for k in range(m+1))

    return _visit(0, abs(a).sum(axis=1), list(groups.items())), nodes


@_method("Suffix spectrum automaton", "reachable sums per remaining row", "memo entries",
         "distinct tuples of accepted suffix spectra can double per step")
def _spectrum(a):
    n = a.shape[1]

    @cache
    def _sums(i, j):
        if j == n:
            return frozenset([0])
        return frozenset(t+s*a[i, j] for s in _pm for t in _sums(i, j+1))

    @cache
    def _visit(j, states):
        if not all(states):
            return 0
        if j == n:
            return 1
        return sum(_visit(j+1, tuple(frozenset(t for t in _sums(i, j+1)
                                               if t+s*a[i, j] in row)
                                     for i, row in enumerate(states))) for s in _pm)

    root = tuple(frozenset(t for t in _sums(i, 0) if _lo <= t <= _hi) for i in range(len(a)))
    return _visit(0, root), _visit.cache_info().currsize


def _search(a, mode):
    nodes = 0

    def _visit(x, b, k=None):
        nonlocal nodes
        nodes += 1
        n = b.shape[1]
        if k is None:
            r = abs(b).sum(axis=1)
            tag = _classify(x-r, x+r)
        else:
            v = np.sort(b, axis=1)
            t = x-v.sum(axis=1)
            tag = _classify(t+2*v[:, :k].sum(axis=1), t+2*v[:, n-k:].sum(axis=1))
        if tag is not None:
            return tag*(2**n if k is None else comb(n, k))
        if mode == "parity" and n > 1:
            return sum(_visit(x, np.column_stack((b[:, 0]+s*b[:, 1], b[:, 2:]))) for s in _pm)
        if mode == "components":
            active = (x-r < _lo) | (x+r > _hi)
            c = b[active]
            group = np.arange(n) == 0
            while True:
                rows = c[:, group].any(axis=1)
                grow = group | c[rows].any(axis=0)
                if np.array_equal(group, grow):
                    break
                group = grow
            if not group.all():
                y = x[active]
                return _visit(y[rows], c[rows][:, group])*_visit(y[~rows], c[~rows][:, ~group])
        return sum(_visit(x+s*b[:, 0], b[:, 1:], None if k is None else k-(s == 1))
                   for s in _pm)

    x = np.zeros(len(a), dtype=int)
    count = (sum(_visit(x, a, k) for k in range(a.shape[1]+1))
             if mode == "layers" else _visit(x, a))
    return count, nodes


for _mode, _name, _inputs, _limit in [
    ("box", "Interval branching", "remaining absolute sums", "mixed boxes may reach singletons"),
    ("layers", "Cardinality layers", "ordered extremes at fixed weight", "mixed layers split to leaves"),
    ("parity", "Relative sign partition", "two column sum or difference", "relative signs can stay unresolved"),
    ("components", "Dynamic component product", "incidence after retiring safe rows", "dense active rows keep signs coupled"),
]:
    _method(_name, _inputs, "calls", _limit)(lambda a, mode=_mode: _search(a, mode))


def _halves(a):
    def _values(b):
        return np.array(list(product(_pm, repeat=b.shape[1]))) @ b.T
    return tuple(_values(b) for b in np.hsplit(a, 2))


@_method("Threshold bitmap join", "sorted right half projections", "mask intersections",
         "each bitmap has one bit per right half assignment")
def _bitmap(a):
    x, y = _halves(a)
    masks = [(1 << len(y))-1]*len(x)
    steps = 0
    for u, v in zip(x.T, y.T, strict=True):
        prefix = [0]
        for i in v.argsort():
            prefix.append(prefix[-1] | (1 << int(i)))
        w = np.sort(v)
        for j, t in enumerate(u):
            if masks[j]:
                steps += 1
                masks[j] &= prefix[w.searchsorted(_hi-t, "right")] ^ prefix[w.searchsorted(_lo-t)]
    return sum(m.bit_count() for m in masks), steps


@_method("Product of two spatial trees", "extrema of paired half clouds", "rectangle checks",
         "thin diagonal pass sets may force singleton rectangles")
def _spatial(a):
    nodes = 0

    def _visit(x, y):
        nonlocal nodes
        nodes += 1
        tag = _classify(x.min(0)+y.min(0), x.max(0)+y.max(0))
        if tag is not None:
            return tag*len(x)*len(y)
        if len(y) > len(x):
            x, y = y, x
        j = np.ptp(x, axis=0).argmax()
        return sum(_visit(z, y) for z in np.array_split(x[x[:, j].argsort()], 2))

    return _visit(*_halves(a)), nodes


def _factor(m):
    m = m.copy()
    left, right = [], []
    while m.any():
        i, j = np.argwhere(m)[0]
        col = m[:, j].copy()
        row = m[i]*pow(int(m[i, j]), -1, 257) % 257
        left.append(col)
        right.append(row)
        m = (m-np.outer(col, row)) % 257
    return np.stack(left, axis=1), np.stack(right, axis=0)


@_method("Rank compression over F257", "outer products of half value classes", "peak product width",
         "rank can saturate the half cube and stock counts need more moduli")
def _rank(a):
    x, y = _halves(a)
    l = np.ones((len(x), 1), dtype=np.int64)
    r = np.ones((1, len(y)), dtype=np.int64)
    peak = 1
    for u, v in zip(x.T, y.T, strict=True):
        groups = np.unique(v)
        z = u[:, None]+groups
        p = (_lo <= z) & (z <= _hi)
        q = groups[:, None] == v
        l = (l[:, :, None]*p[:, None, :]).reshape(len(u), -1)
        r = (r[:, None, :]*q).reshape(-1, len(v))
        peak = max(peak, r.shape[0])
        if not l.any():
            return 0, peak
        l, t = _factor(l)
        r = t @ r % 257
        if not r.any():
            return 0, peak
        t, r = _factor(r)
        l = l @ t % 257
    return int(l.sum(0) @ r.sum(1) % 257), peak


def _forbidden(a):
    cubes = set()
    for side, limit in ((a, _hi), (-a, -_lo)):
        for row in side:
            pos = sum(1 << j for j, v in enumerate(row) if v > 0)
            weights = sorted(((int(abs(v)), 1 << j) for j, v in enumerate(row) if v),
                             reverse=True)
            r = sum(w for w, _ in weights)

            def _extend(j, mask, margin, room):
                if margin > 0:
                    cubes.add((mask, mask & pos))
                elif room > 0 and j < len(weights):
                    w, bit = weights[j]
                    _extend(j+1, mask | bit, margin+2*w, room)
                    _extend(j+1, mask, margin, room-2*w)

            _extend(0, 0, -r-limit, r-limit)
    return sorted(cubes, key=lambda p: (p[0].bit_count(), p))


def _size(n, mask):
    return 1 << (n-mask.bit_count())


@_method("Disjoint cube subtraction", "minimal forbidden literal sets", "peak live cubes",
         "success set can fragment into exponentially many cubes")
def _subtract(a):
    states = [(0, 0)]
    peak = 1
    for m, v in _forbidden(a):
        new = []
        for k, w in states:
            if (v ^ w) & k & m:
                new.append((k, w))
                continue
            while m & ~k:
                bit = (m & ~k) & -(m & ~k)
                k |= bit
                w |= v & bit
                new.append((k, w ^ bit))
        states = new
        peak = max(peak, len(states))
    return sum(_size(a.shape[1], k) for k, _ in states), peak


@_method("Signed intersection table", "coalesced literal conjunctions", "peak nonzero coefficients",
         "up to three states per sign even before integer weights")
def _intersections(a):
    states = {(0, 0): 1}
    peak = 1
    for m, v in _forbidden(a):
        new = Counter(states)
        for (k, w), z in states.items():
            if not ((v ^ w) & k & m):
                new[m | k, v | w] -= z
        states = {key: z for key, z in new.items() if z}
        peak = max(peak, len(states))
    return sum(_size(a.shape[1], k)*z for (k, _), z in states.items()), peak


@_method("Residual clause cache", "forbidden literals and unit propagation", "cached formulas",
         "even one row can have exponentially many minimal clauses")
def _clauses(a):
    @cache
    def _count(n, clauses):
        if not clauses:
            return 2**n
        m, v = min(clauses, key=lambda c: c[0].bit_count())
        if not m:
            return 0
        b = m & -m
        branches = (b ^ v,) if m == b else (0, b)
        return sum(_count(n-1, frozenset((k & ~b, w & ~b) for k, w in clauses
                                         if not (k & b & (s ^ w)))) for s in branches)

    return _count(a.shape[1], frozenset(_forbidden(a))), _count.cache_info().currsize


@_method("Reduced binary decision diagrams", "shared Boolean cofactors", "interned nodes",
         "intermediate conjunction diagrams can dominate final size")
def _diagram(a):
    n = a.shape[1]
    nodes = [(n, 0, 0), (n, 1, 1)]
    ids = {}

    def _node(i, l, r):
        if l == r:
            return l
        key = i, l, r
        if key not in ids:
            ids[key] = len(nodes)
            nodes.append(key)
        return ids[key]

    @cache
    def _meet(u, v):
        if u < 2 or v < 2 or u == v:
            return 0 if not u or not v else max(u, v)
        i, l, r = nodes[u]
        j, s, t = nodes[v]
        if i > j:
            return _meet(v, u)
        return _node(i, _meet(l, s if i == j else v), _meet(r, t if i == j else v))

    @cache
    def _row(row, i, x):
        if i == n:
            return int(_lo <= x <= _hi)
        return _node(i, *(_row(row, i+1, x+s*row[i]) for s in _pm))

    @cache
    def _count(u, i):
        if u < 2:
            return u << (n-i)
        j, l, r = nodes[u]
        return (_count(l, j+1)+_count(r, j+1)) << (j-i)

    root = 1
    for c in a.tolist():
        root = _meet(root, _row(tuple(c), 0, 0))
    return _count(root, 0), len(nodes)-2


@_method("Bit sliced ripple carry", "nonnegative increments and sign planes", "plane additions",
         "each plane still contains two to the sign count bits")
def _planes(a):
    n = a.shape[1]
    full = (1 << (1 << n))-1
    signs = [full//((1 << (1 << j))+1) for j in range(n)]
    live = full
    steps = 0
    for row in a.tolist():
        r = sum(map(abs, row))
        plane = [0]*(2*r).bit_length()
        for b, c in zip(signs, row, strict=True):
            if c < 0:
                b ^= full
            inc = 2*abs(c)
            carry = 0
            for j, old in enumerate(plane):
                steps += 1
                add = b if (inc >> j) & 1 else 0
                plane[j] = old ^ add ^ carry
                carry = (old & add) | ((old ^ add) & carry)
            assert not carry

        def _less(t):
            if t <= 0 or t > 2*r:
                return full if t > 2*r else 0
            z = 0
            for j, mask in enumerate(plane):
                z = (z | (full ^ mask)) if (t >> j) & 1 else z & ~mask
            return z

        live &= _less(_hi+1+r) & ~_less(_lo+r)
    return live.bit_count(), steps


def _polynomial(a, algebra):
    n = a.shape[1]
    f = {0: 2**n if algebra == "walsh" else 1}
    pairs = 0
    for row in a.tolist():
        @cache
        def _terms(j, t):
            if j == n:
                return {0: 1} if _lo <= t <= _hi else {}
            l = _terms(j+1, t-row[j])
            r = _terms(j+1, t+row[j])
            p = Counter(l)
            if algebra == "walsh":
                p.update(r)
            for k in l.keys() | r.keys():
                p[k | (1 << j)] = r.get(k, 0)-l.get(k, 0)
            return {k: v for k, v in p.items() if v}

        g = _terms(0, 0)
        h = Counter()
        pairs += len(f)*len(g)
        for k, v in f.items():
            for j, w in g.items():
                h[k ^ j if algebra == "walsh" else k | j] += v*w
        f = {k: v for k, v in h.items() if v}
        if algebra == "walsh":
            assert all(v % 2**n == 0 for v in f.values())
            f = {k: v//2**n for k, v in f.items()}
    if algebra == "walsh":
        return f.get(0, 0), pairs
    return sum(v*_size(n, k) for k, v in f.items()), pairs


@_method("Walsh character convolution", "sign products with XOR multiplication", "term pairs",
         "dense spectra need four to the sign count products per site")
def _walsh(a):
    return _polynomial(a, "walsh")


@_method("Idempotent monomial product", "zero one monomials with union multiplication", "term pairs",
         "large signed coefficients survive despite a small final count")
def _mobius(a):
    return _polynomial(a, "mobius")


@_method("Lexicographic interval merge", "ordered runs of passing signs per row", "peak runs",
         "a constraint on the last sign alternates across the whole cube")
def _runs(a):
    n = a.shape[1]
    runs = [(0, 2**n)]
    peak = 1
    for row in a.tolist():
        @cache
        def _list(i, t):
            if i == n:
                return [(0, 1)] if _lo <= t <= _hi else []
            l = _list(i+1, t-row[i])
            half = 1 << (n-1-i)
            r = [(u+half, v+half) for u, v in _list(i+1, t+row[i])]
            if l and r and l[-1][1] == r[0][0]:
                return l[:-1]+[(l[-1][0], r[0][1])]+r[1:]
            return l+r

        allowed = _list(0, 0)
        peak = max(peak, len(allowed))
        new = []
        i = j = 0
        while i < len(runs) and j < len(allowed):
            l, r = runs[i]
            u, v = allowed[j]
            if max(l, u) < min(r, v):
                new.append((max(l, u), min(r, v)))
            i += r <= v
            j += v <= r
        runs = new
        peak = max(peak, len(runs))
    return sum(v-u for u, v in runs), peak


@_method("Bucket elimination", "local factors for forbidden literals", "peak output table",
         "eliminating a sign can couple all its neighbors")
def _buckets(a):
    n = a.shape[1]
    factors = []
    peak = 1
    for mask, values in _forbidden(a):
        scope = {i for i in range(n) if mask >> i & 1}
        f = np.ones([2 if j in scope else 1 for j in range(n)], dtype=int)
        f[tuple((values >> j) & 1 for j in range(n))] = 0
        factors.append((scope, f))
    for i in range(n):
        bucket = [(s, f) for s, f in factors if i in s]
        factors = [(s, f) for s, f in factors if i not in s]
        scope = set().union(*(s for s, _ in bucket))-{i}
        out = np.zeros([2 if j in scope else 1 for j in range(n)], dtype=int)
        for k in (0, 1):
            v = 1
            for _, f in bucket:
                v = v*f.take([k], axis=i)
            out += v
        peak = max(peak, out.size)
        factors.append((scope, out))
    return int(np.prod([f.item() for _, f in factors])), peak


def _multiply(f, g):
    h = set()
    for i in f:
        for j in g:
            h ^= {i | j}
    return h


@_method("Quadratic Boolean character sum", "algebraic normal form of admission", "character calls",
         "expansion and high degree branching can both be exponential")
def _character(a):
    f = {0}
    for m, v in _forbidden(a):
        term = {v}
        free = m ^ v
        while free:
            bit = free & -free
            term |= {x | bit for x in term}
            free ^= bit
        f = _multiply(f, term ^ {0})
    nodes = 0

    def _sum(g, n):
        nonlocal nodes
        nodes += 1
        xy = max(g, key=int.bit_count, default=0)
        if xy.bit_count() <= 1:
            return 0 if xy else (-1 if g else 1) << n
        x = xy & -xy
        rem = {u for u in g if not u & x}
        d = {u ^ x for u in g if u & x}
        if xy.bit_count() > 2:
            return _sum(rem, n-1)+_sum(rem ^ d, n-1)
        y = xy ^ x
        q = {u ^ y for u in rem if u & y}
        h = {u for u in rem if not u & y}
        return 2*_sum(h ^ _multiply(d ^ {y}, q), n-2)

    n = a.shape[1]
    return (2**n-_sum(f, n))//2, nodes


@_method("Residual symmetry quotient", "oriented constraints up to row and sign permutations", "orbit keys",
         "generic active systems lack nontrivial symmetries")
def _symmetry(a):
    def _key(b, gaps):
        norm = abs(b).sum(axis=1)
        if (gaps < -norm).any():
            return None
        active = gaps < norm
        b, gaps = b[active], gaps[active]
        cols = []
        for c in b.T:
            plus = sorted(zip(gaps, c))
            minus = sorted(zip(gaps, -c))
            cols.append((min(plus, minus), c if plus <= minus else -c))
        cols.sort(key=lambda pair: pair[0])
        rows = np.array([c for _, c in cols], dtype=int).T if cols else b
        return b.shape[1], tuple(sorted(set(zip(gaps, map(tuple, rows)))))

    @cache
    def _count(key):
        if key is None:
            return 0
        n, rows = key
        if not rows:
            return 2**n
        gaps, b = map(np.array, zip(*rows))
        return sum(_count(_key(b[:, 1:], gaps-s*b[:, 0])) for s in _pm)

    gaps = np.repeat([_hi, -_lo], len(a))
    return _count(_key(np.vstack([a, -a]), gaps)), _count.cache_info().currsize


@_method("Parity consequences of narrow rows", "modulo four after dividing row gcd", "branch calls",
         "multiple residues usually persist until late")
def _congruence(a):
    calls = 0

    def _visit(x, b):
        nonlocal calls
        calls += 1
        n = b.shape[1]
        radius = abs(b).sum(axis=1)
        active = (x-radius < _lo) | (x+radius > _hi)
        if not active.any():
            return 2**n
        basis = {}
        exact = True
        for row, t, r in zip(b[active], x[active], radius[active], strict=True):
            g = int(np.gcd.reduce(row))
            if not g:
                return 0
            lo, hi = max(_lo, t-r), min(_hi, t+r)
            start = t-row.sum()
            allowed = [k for k in range(2) if lo+(start+2*g*k-lo) % (4*g) <= hi]
            if not allowed:
                return 0
            for k in allowed:
                base = start+2*g*k
                exact &= t-r+(base-t+r) % (4*g) >= lo
                exact &= t+r-(t+r-base) % (4*g) <= hi
            if len(allowed) == 1:
                m = sum(1 << i for i, w in enumerate(row) if (w//g) % 2)
                v = allowed[0]
                while m:
                    p = m & -m
                    if p not in basis:
                        basis[p] = m, v
                        break
                    h, u = basis[p]
                    m ^= h
                    v ^= u
                if not m and v:
                    return 0
        if exact:
            return 1 << (n-len(basis))
        return sum(_visit(x+s*b[:, 0], b[:, 1:]) for s in _pm)

    return _visit(np.zeros(len(a), dtype=int), a), calls


def _csv(values):
    return ",".join(map(str, values))


def _main():
    cases = list(_panel().values())
    counts = []
    for a in cases:
        y = _signs() @ a.T
        counts.append(int(((_lo <= y) & (y <= _hi)).all(axis=1).sum()))
    assert counts == [256, 169, 132, 84, 157, 0, 4, 12]
    assert len(_methods) == 22
    for i, (fn, name, inputs, metric, limit) in enumerate(_methods, 1):
        results, work = zip(*(fn(a) for a in cases))
        assert list(results) == counts, (name, results, counts)
        _record(f"d{i:02}", name, inputs, "exact",
                f"passes={_csv(results)} {metric}={_csv(work)}", limit)


if __name__ == "__main__":
    _main()
