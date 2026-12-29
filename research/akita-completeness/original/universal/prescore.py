from fractions import Fraction as Q

import coupled as c
import highcharge as h
import prefixweighted as p

assert __debug__
FEES = Q(49, 100000 * 2**136) + Q(1, 2**1490) + Q(1, 2**147)
SCHEDULES = (
    ((0, 5000, 3750, 3400, 3300), Q(284, 1000)),
    ((0, 4720, 3600, 3300, 3200), Q(74, 1000)),
    ((0, 4200, 3200, 3000, 2900), Q(48, 10000)),
)


def penalties(occurrences):
    groups = set(occurrences)
    late = {i for i in groups if i >= 230}
    early = {i for i in groups if 160 <= i < 230}
    opening = groups - late - early
    assert len({i % 10 for i in opening}) == len(opening)

    def valid(raw):
        return len({i % 10 for i in raw}) == len(raw)

    if not late:
        shared = {i for i in early if sum(j % 10 == i % 10 for j in early) == 1}
        split = {min(i for i in early if i % 10 == j % 10) for j in early}
        assert valid(split) and valid(early - split | shared)
        return early - shared

    assert len({i // 10 for i in late}) == 1
    assert valid(early)
    second = {i for i in early if i % 10 >= 4 and all(i % 10 != j % 10 for j in late)}
    assert valid(second | late)
    if second == early and all(i % 10 >= 4 for i in opening):
        return set()
    return late | (early - second) | {i for i in opening if i % 10 < 4}


def check_geometry():
    regions = p.regions()
    for cols in p.b.groups(regions):
        members = {i for j in cols for i in regions[j // 8]}
        penalties(members)
        penalties({i for i in members if i < 230})
    for d, fee in ((1, 0), (2, 376), (4, 1165)):
        assert c.plane(Q(d)) * c.EXP <= c.LOW[fee] * c.SCALE
    for n in c.TYPES:
        for sigma in (0, 1):
            cap = (67713, 61413, 71753, 60753)[2 * (n - 9) + sigma]
            slack = cap + 3000 - c.B - (n - 2 - sigma) * c.A
            assert slack >= 17931
    assert c.STEP == Q(20087, 20000)


def reference():
    for d, price in ((1, 5170), (2, 5546)):
        moment = Q(1)
        for weight, n in ((1, 32), (2, 96)):
            moment *= (
                Q(sum(c.HIGH[d * weight * x * x] for x in range(-8, 8)), 16 * c.EXP)
                ** n
            )
        assert moment * c.EXP <= c.LOW[price * d]


def score():
    assert c.POWER == 27 and c.H == 1024
    values = p.totals(lambda *_: Q(1), h.TANGENT)
    assert h.WITNESS == 1300
    witness = 1 + 4 * Q(c.EXP, c.LOW[h.WITNESS])
    print("common charge", float(2**136 * FEES))
    for row, claim in SCHEDULES:
        assert min(row[1:]) >= c.H
        total = 2**136 * (FEES + witness * c.joint_cost(values, row))
        print(row, float(total), float(claim), flush=True)
        assert total < claim


if __name__ == "__main__":
    check_geometry()
    reference()
    score()
