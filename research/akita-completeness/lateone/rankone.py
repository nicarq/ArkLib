from bisect import bisect_right
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations, product

ROWS = tuple(range(9))
INTERIORS = frozenset(range(1, 8))
ENDS = frozenset((0, 8))
ALL = INTERIORS | ENDS


def subsets(items, size):
    return map(frozenset, combinations(sorted(items), size))


def witnesses(rows, block):
    begin = 256 * (8 * block - 124)
    for label in range(
        max(0, (begin - 16768) // 11), (begin + 9 * 256 - 16768 + 10) // 11
    ):
        assert 0 <= label < 1024
        cells = defaultdict(set)
        for delta in range(11):
            row, col = divmod(16768 + 11 * label + delta - begin, 256)
            if row in ROWS:
                cells[row].add(col)
        if cells.keys() <= rows:
            yield cells


def target(rows, band):
    return {
        64 * band + c
        for i in rows
        for c in range(max(0, 8 * i - 4), min(64, 8 * i + 4))
    }


@dataclass(frozen=True)
class Layout:
    rows: frozenset
    block: int
    band: int
    options: tuple
    thin: frozenset


def layout(rows, block, band):
    K = target(rows, band)
    parts = [defaultdict(list) for _ in ROWS]
    thin = set()
    for cells in witnesses(rows, block):
        for i, cols in cells.items():
            if len(cols) == 1:
                thin.add(i)
            side = next((j - i for j in cells if i != j), 0)
            assert side in (-1, 0, 1)
            parts[i][side].append((len(cols), len(cols - K)))
    options = []
    for pieces in parts:
        whole = sorted(c for n, c in pieces[0] if n == 11)
        partial = [(n, c) for n, c in pieces[0] if n < 11]
        assert max(len(partial), len(pieces[-1]), len(pieces[1])) <= 1
        choices = []
        for left, right in product([(0, 0)] + pieces[-1], [(0, 0)] + pieces[1]):
            prices = []
            for width, outside in [(0, 0)] + partial:
                costs = [outside + left[1] + right[1]]
                for c in whole:
                    costs.append(costs[-1] + c)
                prices.append((width, tuple(costs)))
            choices.append((*left, *right, tuple(prices)))
        options.append(tuple(choices))
    return Layout(rows, block, band, tuple(options), frozenset(thin))


def pack(
    data,
    outside,
    stage,
    caps,
    selected=ALL,
    anchor=None,
    later=None,
    stationary=frozenset(),
):
    best = [0, -1000]
    for i, choices in enumerate(data.options):
        nxt = [-1000, -1000]
        for l, x, r, y, prices in choices:
            score = best[int(l != 0)]
            if score < 0 or (r and i not in selected and i + 1 not in selected):
                continue
            cap = caps[i]
            if l and stage[i] <= stage[i - 1]:
                cap -= l
            if r and stage[i] <= stage[i + 1]:
                cap -= r
            off = min(outside, later - 1) if i in stationary else outside
            if anchor is not None and i != anchor:
                exempt = x if anchor == i - 1 else y if anchor == i + 1 else 0
                off = min(off, later + exempt)
            for cut, costs in prices:
                if costs[0] > off or cut > cap:
                    continue
                if i in selected:
                    count = int(bool(cut)) + min(
                        (cap - cut) // 11, bisect_right(costs, off) - 1
                    )
                elif cut:
                    continue
                else:
                    count = 0
                j = int(r != 0)
                nxt[j] = max(nxt[j], score + j + count)
        best = nxt
    return best[0]


def missing(data, i, held, outside):
    budget = 0
    for left, _, right, _, prices in data.options[i]:
        if (left and i - 1 in held) or (right and i + 1 in held):
            continue
        for cut, costs in prices:
            if costs[0] <= outside:
                budget = max(budget, sum(11 - w for w in (cut, left, right) if w))
    return budget


def local_cap(data, i, held, outside, rank):
    base = rank + len(held)
    return base + (base + missing(data, i, held, outside)) // 10


@dataclass(frozen=True)
class Profile:
    f: int
    g: int
    u: int
    v: int
    p: int
    outside: int
    endpoint: int

    @property
    def U(self):
        return max(self.u, self.v)


def profiles(h, e, low=0, high=1):
    n = h + e
    k = 8 * h + 4 * e
    m = (0, 10, 17)[e]
    for f, g in product(range(1, h + 1), range(h + 1)):
        a = min(f, g)
        if not low <= a <= high:
            continue
        for u, v in product(range(e + 1), repeat=2):
            U = max(u, v)
            rank = 8 * max(f, g) + 4 * U
            free = 4 * (e - U)
            ep = min(f + u + (free if u else 0), g + v + (free if v else 0))
            for p in range(max(rank - f - u + 1, rank - g - v), 212):
                o = p - rank + g + v
                H = k + o
                if 11 * p > n * H + m:
                    break
                cost = a * H + (h - a) * (p + a) + e * (p + ep)
                if 11 * p > cost + m + 20 * a + 10 * e:
                    break
                yield Profile(f, g, u, v, p, o, p + ep)


def initial(data, profile):
    p = profile.p
    o = profile.outside
    candidates = {}
    for i in sorted(data.rows & INTERIORS):
        stage = tuple(0 if j == i else 1 if j in INTERIORS else 2 for j in ROWS)
        caps = [p + 1 if j in INTERIORS else profile.endpoint for j in ROWS]
        caps[i] = p if profile.g == 0 else 256
        if pack(data, o, stage, caps) < p:
            continue
        caps[i] = 1
        candidates[i] = i in data.thin and pack(data, o, stage, caps) >= p
    return candidates


def projected(data, profile, candidates, frozen, outside):
    p = profile.p
    pos = p + profile.u - 4 * profile.U
    neg = p + 1 + profile.v - 4 * profile.U
    size_limit = min(pos, neg) if frozen and profile.f == 1 else neg if frozen else pos
    for size in range(1, min(len(data.rows & INTERIORS), size_limit // 8) + 1):
        o = min(outside, neg - 8 * size) if frozen else outside
        for T in subsets(data.rows & INTERIORS, size):
            for i in T & candidates.keys():
                anchor = None if frozen else i
                residual = pos + 1 - 8 * size
                stage = tuple(
                    0 if j == i else 1 if j in T else 2 if j in INTERIORS else 3
                    for j in ROWS
                )
                caps = [p + 1 if j in T and j != i else 256 for j in ROWS]
                rank = min(p, pack(data, o, stage, caps, T, anchor, residual))
                for j in INTERIORS - T:
                    caps[j] = min(p + 1, local_cap(data, j, T, o, rank))
                caps[0] = caps[8] = profile.endpoint
                if pack(data, o, stage, caps, ALL, anchor, residual) >= p:
                    yield i, T, o


def fixed_test(data, profile, possible, outside):
    p = profile.p
    fixed = (data.rows & INTERIORS) - possible
    anchors = fixed - data.thin
    if not anchors:
        return True
    i = min(anchors)
    limit = (p + profile.u - 4 * profile.U) // 8
    for size in range(1, min(limit, len(fixed)) + 1):
        for T in subsets(fixed, size):
            if i not in T:
                continue
            caps = [p if j in T else 256 for j in ROWS]
            stage = tuple(int(j not in T) for j in ROWS)
            rank = min(p, pack(data, outside, stage, caps, T))
            if limit == size:
                for j in INTERIORS - T:
                    caps[j] = local_cap(data, j, T, outside, rank)
                caps[0] = caps[8] = profile.endpoint
                stage = tuple(0 if j in T else 1 if j in INTERIORS else 2 for j in ROWS)
                if pack(data, outside, stage, caps) >= p:
                    return True
            else:
                for j in fixed - T:
                    caps[j] = local_cap(data, j, T, outside, rank)
                caps[0] = caps[8] = profile.endpoint
                for a in possible:
                    stage = tuple(
                        0
                        if j in T
                        else 1
                        if j in fixed
                        else 2
                        if j == a
                        else 3
                        if j in INTERIORS
                        else 4
                        for j in ROWS
                    )
                    for j in possible:
                        caps[j] = 256 if j == a else p + 1
                    if pack(data, outside, stage, caps) >= p:
                        return True
    return False


def survives(data, profile, candidates, counts):
    if not candidates:
        return False
    counts["anchor"] += 1
    thin = {i for i, allowed in candidates.items() if allowed}
    o = profile.outside
    if profile.g == 1 and not thin:
        viable = list(projected(data, profile, candidates, True, o))
        if not viable:
            return False
        o = max(limit for _, _, limit in viable)
    counts["frozen"] += 1
    if profile.f != 1:
        return True
    possible = thin | {i for i, _, _ in projected(data, profile, candidates, False, o)}
    if not possible:
        return False
    counts["moving"] += 1
    return fixed_test(data, profile, possible, o)


def scan():
    for n in range(1, 10):
        counts = Counter()
        for e in range(3):
            h = n - e
            if not 1 <= h <= 7:
                continue
            cases = tuple(profiles(h, e))
            for mid, ends in product(subsets(INTERIORS, h), subsets(ENDS, e)):
                for block, band in product(range(23, 29), range(4)):
                    data = layout(mid | ends, block, band)
                    choices = {}
                    for case in cases:
                        counts["tested"] += 1
                        key = (case.p, case.outside, case.endpoint, case.g == 0)
                        if key not in choices:
                            choices[key] = initial(data, case)
                        if survives(data, case, choices[key], counts):
                            counts["survive"] += 1
                            print(
                                "survivor",
                                n,
                                sorted(mid | ends),
                                block,
                                band,
                                case,
                                flush=True,
                            )
        print("live", n, dict(counts), flush=True)
        assert not counts["survive"]


def high():
    for p in range(1, 212):
        assert 9 * (p - 4) + 17 < 11 * p


if __name__ == "__main__":
    high()
    scan()
    print("High bands excluded. Low bands require both interior ranks at least two.")
