from fractions import Fraction as F

from estimates import cost
from words import Q, SIGNED, extend


def source(b, s):
    if s < 3:
        return (1-2*((b >> s) & 1), 0, 0)
    if s == 3:
        return (1, int(b % 3 == 1), int(b % 3 == 2))
    if s >= 59:
        return ((-1, 1, 2)[b % 3], 0, 0)
    return (1, 0, 0)


def profile(column):
    return 1, int(column == 42), int(column == 43)


def rank(rows):
    basis = []
    for row in rows:
        basis = extend(basis, row, Q)
    return len(basis)


def example():
    rows = [[source(b, s) for s in range(128)] for b in range(8)]
    assert len({tuple(row) for row in rows}) == 8
    unique = {item for row in rows for item in row}
    assert rank(unique) == 3
    profiles = {profile(j) for j in range(2560)}
    assert rank(profiles) == 3
    for v in unique:
        for x in profiles:
            assert sum(a*b for a, b in zip(v, x, strict=True)) in SIGNED
    tail = {profile(j) for j in range(1408, 2560)}
    assert tail == {(1, 0, 0)}
    assert all(profile(j) in tail for j in (*range(44, 50), *range(649, 660)))
    budget = []
    for a in range(10):
        strip = range(64*a+36, 64*a+44)
        t = rank(tail | {profile(j) for j in strip})-rank(tail)
        budget.append(2*t+10*(a < 4))
    assert budget == [14, 10, 10, 10, 0, 0, 0, 0, 0, 0]
    positions = {j//11 for j in range(36, 44)} | {59}
    assert positions == {3, 59}
    assert {row[59] for row in rows} == {(-1,0,0), (1,0,0), (2,0,0)}
    assert len({tuple(row[s] for s in positions) for row in rows}) == 3
    rows[7][3] = (-1,0,0)
    assert len({tuple(row[s] for s in positions) for row in rows}) == 4
    assert cost(14, 3, 1, bands=4, opening_cost=448)[-1] > 1
    print("rank 3, eight global bands, three local bands, per-row budgets", budget)
    assert rows[3][88] == (-1,0,0)
    assert cost(14, 3, 1, 4, 0, 448, 225)[-1] < F(1, 2**143)
    assert cost(14, 3, 1, 4, None, 0, 225)[-1] < F(1, 2**911)
    print("fourth local class fails the initial count and passes with 225 additional shifts")
    rows[6][3] = (-1,0,0)
    assert len({tuple(row[s] for s in positions) for row in rows}) == 5
    assert cost(14, 3, 1, 5, None, 0, 225)[-1] > 1
    print("fifth local class exceeds this estimate even with zero opening cost")


def report():
    for m, r, k in ((12, 5, 0), (12, 6, 1), (12, 7, 3), (12, 8, 5),
                    (14, 1, 0), (14, 2, 1), (14, 3, 3)):
        *_, u, w, risk = cost(m, k, int(k > 0), bands=r, opening_cost=448)
        assert risk < F(1, 2**259)
        print("m,r,k", m, r, k, "full paired", u, w, "under 2^-259")
    example()


if __name__ == "__main__":
    report()
