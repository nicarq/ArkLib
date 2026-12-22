from tensor import allowances, D, TICK
from universal import *
from itertools import combinations
from collections import Counter
from math import ceil

FEE = (
    ((36, 1017580022), (39, 69066662)),
    ((42, 1173),),
    ((45, 125126),),
    ((51, 716249),),
    ((54, 1173),),
    ((57, 12021760), (60, 5842096249)),
    ((63, 6722),),
    ((2, 1173),),
)
BUDGET = allowances()
BUDGET[0] = 10**6
BUDGET[9] = 0


@cache
def basis(full, b):
    cols = {}
    soft = defaultdict(int)
    for r in range(8) if full else [b]:
        first = 8 * 140 + 3 + 11 * r
        cols.update(FEE[r])
        for c, n in Counter(j // 8 for j in range(first, first + 10)).items():
            if n < 3:
                continue
            g = (3 * c + 1) % 64
            if BUDGET[soft[g]] > BUDGET[n]:
                soft[g] = n
    f = 153 if full or b >= 2 else 152
    return cols, soft, tuple(3 * c % 64 for c in range(f, f + 32))


@cache
def vertices(A, b):
    ans = []
    for i in range(b * 128, b * 128 + 128):
        rows = {(16768 + 11 * i + u) // 256 for u in range(11)}
        if any(r < 109 and r % 8 not in A for r in rows):
            continue
        v = {(33 * i + 3 * u) % 64 for u in range(11)}
        m = {(x + 1) % 64 for x in v}
        e = {(2 * r + u) % 64 for r in rows for u in (0, 1)}
        ans.append((i, v, m, e))
    return ans


def plans(A, full, b):
    early = (22, 23)
    d = len({r % 4 for r in A})
    if d <= 2:
        if 3 in A and 4 in A:
            yield set(A), 22
        active = set(A) | {5}
    else:
        active = set(A)
    for k in early:
        yield active, k
    if set(A) & {0, 1, 2, 3, 7}:
        yield active, 24 if b >= 3 and not full else -1


def load(s):
    global raw, partial
    raw = defaultdict(list)
    partial = defaultdict(list)
    for a, g, j, k, b, v in json.load(open("universal.json")):
        if a == s:
            raw[g, j, k].append((b, v))
    for a, j, ready, k, h, price, v in json.load(open("tensor.json")):
        if a == s:
            partial[j, ready, k].append((h, price, v))
    amount.cache_clear()


@cache
def amount(U, j, k):
    ans = {}
    for g in range(4):
        ans[g % 2, 9 if g >= 2 else 0] = min(b * U + f for b, f in raw[g, j, k])
    for ready in range(2):
        for w in range(1, 9):
            ans[ready, w] = min(
                ans[ready, 0],
                min(
                    U * h + f + up(price * D * BUDGET[w], TICK)
                    for h, price, f in partial[j, ready, 0 if ready else k]
                ),
            )
    return ans


def prices(A, full):
    cost = defaultdict(int)
    for j in range(512):
        x = 171 * j % 512 // 16
        q = 171 * (j - 2) % 512
        k = 1 if full else 2 if x == 8 else 0
        for (a, b), v in amount(high_active(A, q), band(j), k).items():
            cost[x, a, b] += v
    return cost


def options(A, full):
    z = prices(A, full)
    W = []
    for b in range(8):
        verts = vertices(A, b)
        if not verts:
            if full:
                return
            continue
        fee, other, F = basis(full, b)
        best = []
        for live, group in plans(A, full, b):
            late = {(28 + 8 * r + v) % 64 for r in live for v in range(8)} | {group}
            for i, T0, m, e in verts:
                hard = late | T0
                total = 0
                for x in F:
                    a = x % 32
                    y = x ^ 32
                    flag = int(x in hard)
                    kind = other.get(y, 0)
                    if y in e and BUDGET[2] < BUDGET[kind]:
                        kind = 2
                    if y in m and BUDGET[1] < BUDGET[kind]:
                        kind = 1
                    if y in hard:
                        kind = 9
                    val = z[a, flag, kind]
                    if y in fee:
                        val = min(val, z[a, flag, 9] + fee[y])
                    if x in fee:
                        val = min(val, z[a, 1, kind] + fee[x])
                        if y in fee:
                            val = min(val, z[a, 1, 9] + fee[x] + fee[y])
                    total += val
                best.append((total, i, b, group, tuple(sorted(live))))
        W.append(max(best))
    if W:
        return (min if full else max)(W)


def evaluate_all(s):
    load(s)
    worst = {}
    size = 0
    for mask in range(1, 256):
        A = tuple(i for i in range(8) if mask >> i & 1)
        d = len({r % 4 for r in A})
        for full in [False, True]:
            z = options(A, full)
            if not z:
                continue
            value, i, b, early, live = z
            size += 1
            k = (full, d)
            worst[k] = max(worst.get(k, ()), (value + 4854, i, A, b, early, live))
    for k, v in sorted(worst.items()):
        print(s, k, v, cost(v[0], s))
    print(
        "worst",
        s,
        size,
        max(worst.values()),
        cost(max(worst.values())[0], s),
        flush=True,
    )
    return max(worst.values())[0]


if __name__ == "__main__":
    print(BUDGET, flush=True)
    for s in [7, 6, 5, 8]:
        evaluate_all(s)
