from os import environ
from fixed_price import *
from functools import lru_cache


def placements(r, b, full):
    if 3 in r and 4 in r:
        yield set(r), {22}
    extended = set(r) | {5}
    yield extended, {22}
    yield extended, {23}
    if {0, 1, 2, 3, 7} & set(r):
        yield extended, {24} if b >= 3 and not full else set()


def solve_early(one, multi):
    worst = {}
    for a in range(1, 256):
        r = tuple(i for i in range(8) if a >> i & 1)
        d = len(set(j % 4 for j in r))
        if d > 2:
            continue
        possible = price.choices(r)
        for full in (False, True):
            if full and not all(possible):
                continue
            rates = price.group_prices(one, multi, full, r)
            sums = []
            for b, V in enumerate(possible):
                if not V:
                    continue
                f = 153 if full or b >= 2 else 152
                F0 = {3 * c % 64 for c in range(f, f + 32)}
                used = range(8) if full else [b]
                opt = {q: v for j in used for q, v in MENU[j]}

                def column(m, g):
                    return rates[int(g in m) + 2 * int((g ^ 32) in m)][g % 32]

                def value(i, live, early):
                    existing = (
                        {(28 + 8 * k + v) % 64 for k in live for v in range(8)}
                        | early
                        | {(33 * i + 3 * u) % 64 for u in range(11)}
                    )
                    z = 0
                    new = []
                    for g in sorted(F0):
                        optional = ({g, g ^ 32} & opt.keys()) - existing
                        candidates = [(column(existing, g), ())]
                        for q in optional:
                            candidates.append(
                                (column(existing | {q}, g) + opt[q], (q,))
                            )
                        if len(optional) == 2:
                            candidates.append(
                                (
                                    column(existing | optional, g)
                                    + sum(opt[j] for j in optional),
                                    tuple(sorted(optional)),
                                )
                            )
                        cost, chosen = min(candidates)
                        new.extend(chosen)
                        z += cost
                    return z, i, b, tuple(new), tuple(sorted(live)), tuple(early)

                sums.append(
                    max(
                        value(i, live, early)
                        for live, early in placements(r, b, full)
                        for i in V
                    )
                )
            chosen = (min if full else max)(sums)
            key = full, d, len(r)
            worst[key] = max(worst.get(key, ()), (chosen[0], r, *chosen[1:]))
    return worst


def verify_extra(worst):
    large = 99403674103
    common = price.additive(0)
    extra = fee(F(772, 10**9), F(45476, 10**6))
    top = common + extra + max(large, max(x[0] for x in worst.values()))
    ratio = F(5000000001, 5000000000)
    b = ceil(ratio * (top - price.FLOOR) + (price.S - price.FLOOR) * F(217, 10**12))
    k = F(price.S - price.FLOOR, 8)
    v = F(1000, 199) / price.GAP * (price.S - price.DEBIT * (k - F(b, 8)))
    print(
        "extra fee",
        extra,
        "price",
        top,
        "error budget",
        b,
        "billionths",
        ceil(10**9 * v),
    )
    assert ceil(10**9 * v) < 11816314924


if __name__ == "__main__":
    one, multi = price.prices(Path(environ["TARIFF"]))
    print("mark variants and fees", MENU)
    worst = solve_early(one, multi)
    for k in sorted(worst):
        print(k, worst[k])
    verify_extra(worst)
