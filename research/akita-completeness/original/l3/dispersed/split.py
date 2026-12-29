from math import ceil

from increments import (
    FIRST,
    REF,
    SECOND,
    SHARE,
    SQUARE,
    F,
    S,
    cache,
    charge,
    coefficients,
    correction,
    earlier,
    mag,
    parts,
    physical,
    risk,
    spec,
    tests,
    whole_density,
)
from local import improved


@cache
def newcharge(b, h, single=0, small=False):
    length, tau = (6, 2) if h == -9 else (7, 3)
    one = improved(b, 1, length, abs(h), 4, tau - 1)
    wide = improved(b, 1, length, abs(h), 4, tau)
    assert one <= wide
    two = risk(b, 2, 10 if b == 6 else 9, 4, 1)[-1]
    if single:
        weights = tuple(int(i == physical(b).index(3)) for i in range(10))
        share = SHARE * F(single, 10)
        fn = lambda i: coefficients(0, 3)
    else:
        weights = tuple(F(8, 5) if 10 * b + i in (98, 99) else 1 for i in range(10))
        share = SHARE
        fn = lambda i: coefficients(b, i)
    a, r, c, d = zip(
        *(tuple(w * x for x in fn(i)) for w, i in zip(weights, physical(b)))
    )
    offset = 8 * (sum(a) + SECOND * sum(c))
    sums = []
    for base, n, z in ((FIRST, 4, r), (SQUARE, 2, c)):
        grid, full, linked = tests(base, n, z)
        price = one * full
        if not small:
            price += (wide - one) * (full - ((sum(z) - max(z)) * mag(base)) ** n)
        sums.append(
            parts(earlier * (whole_density * grid + price + two * linked) / share, n)
        )
    grid, full, linked = correction(d)
    price = one * full
    if not small:
        price += (wide - one) * max(d) * sum(t**6 for t in spec)
    last = earlier * (whole_density * grid + price + two * linked) / share
    return tuple(sum(col) / 1000 for col in zip((offset, F()), *sums, (F(), last)))


def change(b, h, single=0, small=False):
    return tuple(
        max(F(), a - z)
        for a, z in zip(newcharge(b, h, single, small), charge(b, REF, single))
    )


def add(h, high):
    responses = [change(b, h) for b in range(6, 10)]
    opening14 = tuple(
        max(x) if high else F() for x in zip(change(7, h, 10), change(8, h, 10))
    )
    X, Y = change(8, h, 3)
    low, y = change(8, h, 3, True)
    assert (X, Y) == change(9, h, 3) and (low, y) == change(9, h, 3, True)
    assert low <= X and y <= Y
    extra = (12 * X, F(3, 10) * (4 * Y + 16 * y))
    return tuple(
        sum(xs) + 2 * v + z for xs, v, z in zip(zip(*responses), opening14, extra)
    )


def report(h):
    q, s, l = F(158746444329, 160000000000), F(79548, 10**5), F(64, 100)
    B = F(19190611, 32000000)
    for high, (a, b) in enumerate([(347276971, 97104203), (348795053, 91757077)]):
        if high and h == -9:
            continue
        da, db = add(h, high)
        print(
            "profile",
            h,
            "high",
            high,
            "increase",
            ceil(S * da),
            ceil(S * db),
            flush=True,
        )
        den = q - s * (B + F(a, S) + da)
        assert den > 0

        def total(m, b=b, db=db, den=den):
            return ceil(
                (l * F(200, 199) * m + s * SHARE * (b + S * db)) / den
                + F(18364866, 1000)
            )

        print("total", a, *map(total, (783776, 798025, 841062)), flush=True)
        assert total(841062) < 4000000


if __name__ == "__main__":
    assert __debug__
    for b, ex in enumerate(
        [
            (6602886, 4012814),
            (5900762, 4065726),
            (5871563, 4065254),
            (8910665, 5772768),
        ],
        6,
    ):
        assert tuple(ceil(x * S) for x in charge(b, REF)) == ex
        print("paired bias", b, ceil(risk(b, 2, 10 if b == 6 else 9, 4, 1)[-1] * 2**80))
    for h in (10, 9, -9):
        report(h)
