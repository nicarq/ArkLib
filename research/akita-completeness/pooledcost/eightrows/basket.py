from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import ceil, floor

from gridtail import quote
from groups import count, grid, physical, placements, responses, windows
from hinge import earlier, weights, whole_density
from onetest import single

PAIRS = ((1, 2), (4, 5), (10, 11))
BILLION = 10**9
SLOPE = F(2568200, 94351)
SHARE = F(241, 10**6)
BASE = F(2307, BILLION) + F(200, 199 * 65536)
RAW = F(1000421, 995000)
SCHEDULES = tuple({0, 3, *v} for v in product(*PAIRS))


@cache
def sets(b, n):
    s = set()
    for p in placements((b, "whole", 0)):
        remaining = list(physical(b))
        for i in p:
            remaining.remove(i)
        if b in responses:
            for i in set(remaining):
                r = list(remaining)
                r.remove(i)
                for z in combinations(r, n - 1 - count(b)):
                    s.add((p, (i,), tuple(sorted(z))))
        else:
            assert n == 10
            s.add((p, (), tuple(sorted(remaining))))
    return s


@cache
def known(kind, p, share):
    t, f = quote(kind, p, share)
    return t, f * earlier * whole_density


@cache
def alternatives(b, n, share):
    choices = []
    for p, i, z in sets(b, n):
        t, f = known("whole", p, share)
        if i:
            u, g = known("half", i, share)
            t += u
            f += g
        for j in z:
            a, _, _, _, r = single(j, share)
            t += a
            if b in responses:
                f += r
        choices.append((t, f))
    return tuple(choices)


@cache
def block(b, n, share):
    return tuple(map(max, zip(*alternatives(b, n, share), strict=True)))


def costs(share):
    main = tall = told = 0
    for b, kind, _ in grid:
        if kind == "whole" and b not in responses:
            upper, _ = block(b, 10, share)
            tall += upper
            told += upper
            main += max(known(kind, p, share)[1] for p in placements((b, kind, 0)))
    wind = norm = absolute = link = 0
    for k in windows:
        options = [single(i, share) for (i,) in placements(k)]
        wind += max(v[1] for v in options)
        norm += 10 * earlier * max(v[2] for v in options)
        absolute = max(absolute, max(v[2] for v in options) / weights[k])
        link = max(link, 2 * max(v[3] for v in options) / weights[k])
    ratio = max(norm / 30537415881180805870269, absolute / 2**75, link / 48)
    told += sum(block(b, 6, share)[0] for b in responses)
    assert sorted(responses) == [0, 1, 2, 3, 4, 5, 10, 11]

    def high(k):
        return max(
            sum(block(b, 8 if b in extra else 6, share)[k] for b in responses)
            for extra in SCHEDULES
        )

    resp = high(1)
    return told, tall + high(0), main, wind, resp, ratio


def payment(items, m):
    old, allrows, main, wind, resp, ratio = items
    loss = F(140, BILLION) * (1 + max(1, ratio * m)) + F(1, 2**76)
    fee = m * (main + wind + resp) + loss
    joint = BASE + F(ceil(fee * BILLION), BILLION)
    budget = (F(1, 250) - joint) / RAW
    return (
        [ceil(F(10**6) * (v + 1 / m)) for v in [old, allrows]]
        + [ceil(BILLION * v) for v in [m * main, m * wind, m * resp, loss, fee]]
        + [ceil(BILLION * joint), floor(BILLION * budget)]
    )


def merge(a, b):
    result = {}
    for u, x in a.items():
        for v, y in b.items():
            k = u + v
            if k not in result or result[k] < x + y:
                result[k] = x + y
    return result


@cache
def optional(b, r):
    best = {}
    for p, h, z in sets(b, r):
        singles = sorted((single(i, SHARE)[0] for i in z), reverse=True)
        table = {n: sum(singles[:n]) for n in range(len(z) + 1)}
        for kind, x in (("whole", p), ("half", h)):
            table = merge(table, {0: F(0), len(x): known(kind, x, SHARE)[0]})
        for k, v in table.items():
            best[k] = max(best.get(k, 0), v)
    assert set(best) == set(range(r + 1))
    return best


def thresholds():
    fixed = sum(
        block(b, 10, SHARE)[0]
        for b, kind, _ in grid
        if b not in responses and kind == "whole"
    )
    assert (
        sum(10 for b, kind, _ in grid if b not in responses and kind == "whole") == 150
    )
    values = {}
    for extra in SCHEDULES:
        table = {0: fixed + 1 / SLOPE}
        for b in responses:
            table = merge(table, optional(b, 8 if b in extra else 6))
        assert set(table) == set(range(59))
        for k, v in table.items():
            values[k] = max(values.get(k, 0), v)
    return {k: F(ceil(v * 10**6), 10**6) for k, v in values.items()}


def main():
    print("slope", SLOPE)
    print(
        "share per million, cutoffs per million at 198 and 208, ppb for fixed whole, windows, response, loss, total, joint and sufficient raw cost"
    )
    for j in (
        108,
        150,
        180,
        210,
        240,
        241,
        270,
        300,
        350,
        400,
        450,
        500,
        600,
        700,
        850,
        1000,
    ):
        print(j, *payment(costs(F(j, 10**6)), SLOPE))
    data = costs(SHARE)
    row = payment(data, SLOPE)
    limits = thresholds()
    assert row[:2] == [230757, 249926]
    assert row[-3:] == [208194, 225837, 3753712]
    assert max(limits.values()) == limits[58] == F(row[1], 10**6)
    print("window ratio upper thousandths", ceil(max(1, SLOPE * data[-1]) * 1000))
    print("cutoffs in millionths for 150 through 208 images")
    print(*(int(limits[k] * 10**6) for k in range(59)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
