from functools import cache

from adapt import grade, l
from divisor import Q, bit, existing
from maskgrade import grades, six
from packlaw import checks
from pairbound import load
from phasetable import schedule

assert __debug__


@cache
def shifted(n, opening, height, k, mixed=False):
    assert mixed
    index = (height + 49) // 50
    z = l.openbase(n, opening)
    assert len(z) >= index + 1460
    return z[index : index + 1460]


def ordinary(b, height):
    t, a, _, _ = schedule[b]
    g, h = grades[b], six[b]
    l.PL = Q(10, 100)
    l.PH = l.PM = 1 - l.PL
    l.highcurve = shifted
    return grade(
        height,
        h[2],
        (g[-2], h[-2]),
        a,
        Q(t, 100),
        alpha=Q(0),
        grid=[height],
        mu=(g[-1], h[-1]),
        table=load(),
        bases=checks[b],
    )


def main(height):
    endpoint, prior = existing()
    previous = 0
    total = Q(0)
    for b in (12, 26, 35, 45, 55, 70, 80, 90, 100, 110, 120, 140, 150):
        e = ordinary(b, height) // 1
        print("grade", b, "bits", e, flush=True)
        total += min(1, 15 * bit(previous)) * bit(max(0, e))
        previous = b
    total += 15 * bit(previous)
    cost = 4 * (total + 512 * bit(161)) + endpoint + prior
    print("height", height, "fraction of 2^-136", float(cost * 2**136), flush=True)
    assert cost < Q(62, 1000) * bit(136)


if __name__ == "__main__":
    import sys

    main(int(sys.argv[1]) if len(sys.argv) > 1 else 3300)
