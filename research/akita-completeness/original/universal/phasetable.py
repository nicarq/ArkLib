from adapt import Q, grade, l
from maskgrade import grades, six
from packlaw import checks

assert __debug__


def run(b, n, tilt, a, cs, step=450, table=None):
    l.PL = Q(16, 100)
    l.PH = Q(14, 100)
    l.PM = 1 - l.PL - l.PH
    g = grades[b]
    h = six[b]
    return grade(
        n,
        h[2],
        (g[-2], h[-2]),
        a,
        Q(tilt, 100),
        alpha=Q(0),
        grid=[n],
        mu=(g[-1], h[-1]),
        tight=True,
        table=table,
        bases=checks[b],
        phase=(b, tuple(Q(x, 10**6) for x in cs), Q(3, 10), step),
    )


schedule = {
    12: (73, (12, 9, 15, 17, 10, 26, 17), (80, 30, 16), 150),
    26: (70, (13, 10, 15, 18, 10, 26, 18), (70, 30, 16), 140),
    35: (67, (13, 10, 15, 19, 11, 26, 19), (70, 30, 16), 134),
    45: (67, (12, 9, 14, 17, 10, 26, 17), (70, 25, 16), 124),
    55: (61, (13, 10, 15, 18, 11, 23, 18), (60, 25, 12), 112),
    70: (55, (13, 10, 14, 19, 11, 23, 19), (60, 25, 12), 94),
    80: (52, (12, 9, 14, 19, 11, 20, 19), (50, 20, 12), 83),
    90: (46, (13, 10, 15, 20, 12, 20, 20), (40, 20, 8), 71),
    100: (43, (12, 10, 15, 20, 11, 19, 20), (40, 15, 8), 62),
    110: (37, (13, 10, 16, 19, 12, 19, 20), (30, 15, 8), 52),
    120: (34, (13, 10, 16, 19, 12, 18, 20), (30, 10, 4), 45),
    140: (28, (13, 11, 16, 19, 12, 18, 19), (20, 5, 4), 33),
    150: (28, (13, 10, 15, 18, 11, 17, 19), (20, 5, 4), 28),
}


def budget():
    from divisor import bit, existing

    endpoint, prior = existing()
    past = 0
    total = Q(0)
    for b, (_, _, _, e) in schedule.items():
        assert b > past
        total += min(1, 15 * bit(past)) * bit(e)
        past = b
    total += 15 * bit(past)
    print("grade mass times 2^143", float(total * 2**143))
    cost = 4 * (total + bit(343)) + endpoint + prior
    print("fraction of 2^-139", float(cost * 2**139))
    assert cost < bit(139)


if __name__ == "__main__":
    budget()
    for b, (u, a, d, e) in schedule.items():
        assert run(b, 11500, u, a, d) >= e
