from math import comb

import columns5
import integrate as it
import narrowgrid
import slicecharge as sc
from integrate import F, N, Q, faces, mass, price

assert __debug__


def boolean(i, x):
    return max(
        min(price(face, x, i, k) for k in range(10, 50))
        for face in (faces.BROAD, faces.EARLY)
    )


def grid(i):
    return [min(price(faces.MAIN, x, i, k) for k in range(10, 115)) for x in sc.BREAKS]


def expectation(y, t):
    return y[0] + sum((b - a) * t[x] for a, b, x in zip(y, y[1:], sc.BREAKS))


def bill(reduced, *, separate=False, native=False, price_grid=grid, face_price=boolean):
    assert not native or separate
    assert reduced or not separate
    t = sc.tails(reduced, separate=separate, native=native)
    p = sc.outside(48)
    roots = {x: min(1, 3 * p(x)) for x in sc.BREAKS[:-1]}
    threshold = 200000
    high = min(1, 12 * sc.outside(64)(threshold) + F(1, 2 ** (108 if reduced else 120)))
    ceilings = 5 if reduced else 4
    if separate:
        high = min(1, 12 * sc.outside(32, double=True)(threshold) + F(1, 2**48))
        ceilings = 8
    values = [F(0)] * (6 if native else 5)
    for i in range(4):
        y = price_grid(i)
        assert y == sorted(y)
        small = face_price(i, threshold)
        top = face_price(i, sc.CAP)
        terms = [
            expectation(y, t),
            F(4 * sc.ROOTS, faces.Q) * expectation(y, roots),
            F(ceilings * y[-1], faces.Q),
            F(2 * top, faces.Q),
            F(14, faces.Q) * (small + top * high),
        ]
        print(i, "range", [round(it.scaled(z), 5) for z in terms], flush=True)
        if native:
            terms.append(y[-1] * columns5.MISSING)
        fee = 225 * comb(3, i) * F(mass(-15 * i * N), Q)
        for j, z in enumerate(terms):
            values[j] += fee * z / Q
    values.extend([F(1, 2**139), F(5 * mass(-96 * N), Q)])
    if native:
        values.extend(
            [columns5.REMOVED_ERROR / 2**133, 16 * columns5.MISSING / faces.Q]
        )
    if not separate:
        values.append(F(mass(-96 * N), Q))
    print("units of 2^-133", *[round(float(z * 2**133), 7) for z in values])
    print("range total" if separate else "fifth total", float(sum(values) * 2**133))
    return 2**133 * sum(values)


def main():
    sc.charges()
    narrowgrid.masks()
    it.Z.update(it.table())
    it.prepare()
    assert bill(False) < F(68, 100)
    assert bill(True) < F(465, 1000)
    assert bill(True, separate=True) < F(508, 1000)
    assert bill(True, separate=True, native=True) < F(528, 1000)


if __name__ == "__main__":
    main()
