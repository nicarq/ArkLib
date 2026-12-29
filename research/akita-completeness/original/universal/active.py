from fractions import Fraction as F
from math import factorial

assert __debug__


def limits(i, rows, columns, b, images, source_cap, response_cap, image_limit):
    digit = 224 * (b // 2) ** 2
    maximum = (6 if i == 3 else 5) * digit + 224 * 4
    suffix = 41664 if i == 3 else 0
    response = []
    for m in range(columns + 1):
        combined = 2 * m * digit
        if i > 3:
            high = min(
                (1 + F(1, L)) * F(2 * response_cap, b * b) + (1 + L) * 56 * m
                for L in range(1, 500)
            )
            combined = min(combined, m * digit + high)
        response.append(combined)

    def limit(other):
        return max(
            (m for m, r in enumerate(response) if r + other <= source_cap), default=-1
        )

    for h in range(rows + 1):
        direct = limit(suffix + maximum * h * (1 + images))
        corrected = limit(suffix + maximum * h + image_limit)
        if i == 3:
            assert corrected >= 80
            if h == 2:
                assert direct >= 163
            if h == 5:
                assert direct >= 82
        print(i, h, direct, corrected)


assert F(496**2 * 40, 21 * 38000) > 12
assert sum(F(12**k, factorial(k)) for k in range(19)) > 140000
assert 128 * 512 * 2 * 40 < 140000 * 39
limits(3, 12, 512, 32, 8, 25033103, 0, 11587041)
limits(4, 8, 256, 64, 7, 47009140, 776026197, 22894820)
limits(5, 7, 128, 64, 8, 36624205, 1457283367, 22894820)
