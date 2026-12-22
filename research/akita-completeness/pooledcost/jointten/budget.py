from fractions import Fraction as F
from math import ceil, floor

from address_cost import BASE
from gridtail import quote
from groups import physical
from hinge import earlier, whole_density
from joint_price import adjusted, terms
from partial_price import RATE, single
from payments import omitted
from weighted_tail import PREPAID, RETRY, B, lines
from window_prices import SCALE, SHARE
from window_rank import OBSERVATIONS

MEAN = F(919375, SCALE)


def whole(kind, p, k=1):
    t, f = quote(kind, tuple(sorted(p)), SHARE)
    return k * t, k * f * earlier * whole_density / SHARE


def positions():
    left = set(range(290, 294))
    assert len({u % 64 for u in left}) == 4
    assert not {u % 64 for u in range(150, 160)} & {u % 64 for u in left}
    group = {}
    for u in left:
        assert physical(29)[u - 290] == 0
        for j in range(u % 64, 300, 64):
            if j != u:
                b, a = divmod(j, 10)
                assert physical(b)[a] == 0
                group.setdefault(b, set()).add(j)
    assert group.pop(9) == {98, 99}
    assert all(b in BASE for b in group)
    assert {b: len(values) for b, values in group.items()} == {
        3: 4,
        10: 2,
        16: 4,
        22: 4,
    }
    print(
        "additional partners by block",
        *(f"{b}={sorted(h)}" for b, h in sorted(group.items())),
    )
    return [whole("whole", (0,) * len(h), 2) for h in group.values()]


def row(title, terms):
    a, b = (sum(x) for x in zip(*terms, strict=True))
    assert a >= 0 and b >= 0
    print(title, *(ceil(r * SCALE) for r in (a, b, a + b)))
    return a, b


def common():
    print("price, coefficient of v, coefficient of share, sum in billionths")
    yield row("original 23", [whole("whole", physical(b)) for b in BASE])
    yield row("four omissions", [(4 * omitted(0), 0)])
    yield row("fourteen partners twice", positions())
    yield row(
        "response groups with two partners",
        [
            (a / 1000, b / 1000)
            for r in OBSERVATIONS
            for a, b in terms(r, adjusted(r, (98, 99)), SHARE)
        ],
    )
    one, two, three = single()
    yield row(
        "opening 14", [whole("whole", (3,) * 9), (F(one, RATE), F(two + three, RATE))]
    )
    assert tuple(physical(29)[4:]) == (0,) * 6
    yield row("last six", [whole("whole", physical(29)[4:])])
    assert 1000 * F(1, 2**1759) < SHARE / SCALE
    yield row("exceptions", [(0, F(4, SCALE))])


def fee(d):
    if d == 2048:
        return whole("half", (3,) * 10)
    if d == 1024:
        return F(88393189, SCALE), F()
    assert d == 0
    return F(246507138, SCALE), F()


def best(a, b):
    return min(
        ((MEAN * RETRY + s * b * SHARE) / (q - s * (B + a)), i, k, t, q, s)
        for q, s, i, k, t in lines()
        if q > s * (B + a)
    )


def main():
    common_terms = list(common())
    for d in (2048, 1024, 0):
        x, y = row(f"early rank >= {d}", [*common_terms, fee(d)])
        a, b = (F(ceil(t * SCALE), SCALE) for t in (x, y))
        v, i, k, t, q, s = best(a, b)
        if d < 2048:
            v = max(F(4, 1000), v)
        margin = q - s * (B + a)
        assert v * margin >= MEAN * RETRY + s * b * SHARE
        assert PREPAID < F(17923467, 10**12)
        prob = v + F(17923467, 10**12)
        assert ceil(prob * SCALE) == {2048: 3787487, 1024: 5497876, 0: 13804438}[d]
        print("early rank and line", d, i, k, t)
        print(
            "margin in billionths, retained and total bounds",
            floor(margin * SCALE),
            ceil(v * SCALE),
            ceil(prob * SCALE),
        )
        print("full constants", q, s)
        if d == 2048:
            print(
                "lower margin and upper right side at scale 10^12",
                floor(margin * 10**12),
                ceil((MEAN * RETRY + s * b * SHARE) * 10**12),
            )
            assert prob < F(4, 1000)
            loss = F(4, 1000) - F(ceil(prob * SCALE), SCALE)
            print(
                "sufficient additional raw loss in billionths",
                floor(loss * SCALE / earlier),
            )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
