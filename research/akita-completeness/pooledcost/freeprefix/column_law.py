from fractions import Fraction as F
from functools import cache
from math import isqrt

from groups import combine, moments, physical


def images(b, omit, joint):
    if b == 29:
        return (moments("res", (0,)),) * 10
    columns = []
    for a, i in enumerate(physical(b)):
        u = 10 * b + a
        if omit and u == 150:
            continue
        multiplier = 3 if omit and u % 64 == 150 % 64 else 1
        columns.append(
            tuple(x * multiplier**j for j, x in enumerate(moments("whole", (i,))))
        )
    if not joint:
        return tuple(columns)
    law = (F(1),) + (F(0),) * 6
    for column in columns:
        law = combine(law, column)
    return (law,)


@cache
def weights(omit, joint):
    laws = [(b, law) for b in range(30) for law in images(b, omit, joint)]
    widths = []
    for _, y in laws:
        z = y[2]
        widths.append(1 + isqrt(z.numerator * 10**20 // z.denominator))
    return tuple(
        (b, law, F(w, sum(widths))) for (b, law), w in zip(laws, widths, strict=True)
    )
