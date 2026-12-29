from math import ceil

from increments import REF, SHARE, F, S, charge, coefficients, physical, risk, terms
from local import improved


def adjusted(b, h, t, single=0):
    cap = improved(b, 1, 7, h, 4, t)
    two = risk(b, 2, 10 if b == 6 else 9, 4, 1)[-1]
    if single:
        weights = tuple(int(i == physical(b).index(3)) for i in range(10))
        share = SHARE * F(single, 10)
        fn = lambda i: coefficients(0, 3)
    else:
        weights = tuple(F(8, 5) if 10 * b + i in (98, 99) else 1 for i in range(10))
        share = SHARE
        fn = lambda i: coefficients(b, i)
    return tuple(
        sum(col) / 1000 for col in zip(*terms(b, weights, share, (cap, two), fn))
    )


def better(h, t):
    a = (
        64715704
        + 6304339
        + 2217250
        + 6655957
        + 36486480
        + [150785782, 169705544, 188625306][t]
    )
    b = (
        8223982
        + 817419
        + 286326
        + 709473
        + 13858028
        + 4
        + [34244921, 35305041, 35306008][t]
    )

    def comp(n):
        return tuple(
            max(0, x - y) for x, y in zip(adjusted(n, h, t, 3), charge(n, REF, 3))
        )

    x, y = comp(8)
    assert (x, y) == comp(9)
    u, v = map(sum, zip(*(adjusted(n, h, t) for n in range(6, 10))))
    a += ceil((12 * x + u) * S)
    b += ceil((6 * y + v) * S)
    q, s, l = F(158746444329, 160000000000), F(79548, 10**5), F(64, 100)
    den = q - s * (F(19190611, 32000000) + F(a, S))

    def total(m):
        return ceil((l * F(200, 199) * m + s * SHARE * b) / den + F(18364866, 1000))

    assert den > 0 and total((1280204, 1233561)[t]) < 4000000
    print(
        "better",
        h,
        t,
        a,
        b,
        *map(total, (1280204, 1254813, 1233561, 1199507)),
        flush=True,
    )


if __name__ == "__main__":
    for h in (9, 10):
        for t in range(2):
            better(h, t)
