import json
from collections import Counter, defaultdict
from functools import cache
from pathlib import Path

from endpoints import FEES, RANGE, SLOPES
from finish import total_price
from guide import Q, up
from tensor import TICK, D, allowances
from universal import band, high_active, tailcap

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
    global menu
    menu = defaultdict(list)
    for h in RANGE[1:]:
        for a, j, ready, k, label, p, b, f in json.loads(
            Path("more" + str(h) + ".json").read_text()
        ):
            if a == s:
                menu[h, j, ready, k, label].append((p, b, f))
    amount.cache_clear()
    quote.cache_clear()
    capped.cache_clear()


@cache
def quote(U, j, k, ready):
    h, U = U
    prices = defaultdict(lambda: 10**16)
    for z, b, f in menu[h, j, ready, 0 if ready else k, "branch"]:
        prices[z] = min(prices[z], U * b + f)
    return tuple(prices[m] for m in FEES)


@cache
def capped(A, full, x, ready, y, score):
    a = x % 32
    k = 1 if full else 2 if a == 8 else 0
    assert x ^ 32 == y
    gain = 0
    if y in [*range(4), 22, 23, *range(27, 47), *range(48, 52), *range(53, 64)]:
        gain = 4236
    if y in [12, 13]:
        gain = 6042
    if y == 52:
        gain = 1812
    if not gain:
        return score
    sums = []
    for u in range(16):
        j = 3 * (16 * a + u) % 512
        q = 171 * (j - 2) % 512
        sums.append((activity(A, q), band(j)))
    prices = zip(*(quote(U, j, k, ready) for U, j in sums), strict=True)
    return min(
        score,
        min(
            16 * (14336 - gain) * m + sum(vals)
            for m, vals in zip(FEES, prices, strict=True)
        ),
    )


@cache
def activity(A, p):
    top = 0
    for j in range(p, 30720, 512):
        if j < 12288:
            top += 14336
        elif j < 29888:
            r = (j - 12288) // 32 if j < 15808 else (j - 15808) // 128
            if r % 8 in A or r == 109:
                top += 14336
        else:
            top += tailcap(j - 29696)[0]
    return next(h for h in RANGE if h >= top), high_active(A, p)


@cache
def amount(U, j, k):
    h = U[0]
    ans = {}
    for ready in [0, 1]:
        kind = 0 if ready else k
        ans[ready, 0] = quote(U, j, k, ready)[0]
        ans[ready, 9] = min(b * U[1] + f for _, b, f in menu[h, j, ready, kind, "hard"])
        for w in range(1, 9):
            ans[ready, w] = min(
                ans[ready, 0],
                min(
                    U[1] * b + f + up(p * D * BUDGET[w], TICK)
                    for p, b, f in menu[h, j, ready, kind, "tensor"]
                ),
            )
    return ans


def prices(A, full):
    cost = defaultdict(int)
    for j in range(512):
        x = 171 * j % 512 // 16
        q = 171 * (j - 2) % 512
        k = 1 if full else 2 if x == 8 else 0
        for (a, b), v in amount(activity(A, q), band(j), k).items():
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
                    if kind != 9:
                        val = min(val, capped(A, full, x, flag, y, z[a, flag, 0]))
                        if x in fee:
                            val = min(
                                val, capped(A, full, x, 1, y, z[a, 1, 0]) + fee[x]
                            )
                    total += val
                best.append((total, i, b, group, tuple(sorted(live))))
        W.append(max(best))
    if W:
        return (min if full else max)(W)


def evaluate_all(s):
    load(s)
    s = Q(s, 16)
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
        print(s, k, v)
    print(
        "worst",
        s,
        size,
        max(worst.values()),
        flush=True,
    )
    assert size == 497
    return max(worst.values())[0]


if __name__ == "__main__":
    print(BUDGET, flush=True)
    for s in SLOPES:
        result = total_price(evaluate_all(s), Q(s, 16))
        assert result == (11392924065, Q(39, 8), 148067920243, 210067920412)
        print("selected fee in billionths, slope, raw and transported budgets", *result)
