from fractions import Fraction
from pathlib import Path

import table

assert __debug__


def read(path):
    data = [list(map(int, row.split())) for row in path.read_text().splitlines()]
    assert all(i * 50 == row[0] for i, row in enumerate(data))
    vals = [row[1] for row in data]
    assert vals == sorted(vals) and vals[-2] < vals[-1] == table.CAP
    return vals


def check():
    u = read(Path(table.__file__).with_name("fourier.txt"))
    prices = [
        read(Path(__file__).with_name(f"direct{count}.txt")) for count in [11, 12]
    ]
    for p, e, v in zip(prices, [54450, 54400], [564019270, 569803405], strict=True):
        assert p[e // 50] <= 975000000 < p[e // 50 + 1]
        assert p[51500 // 50] == v
        assert len(p) > len(u)
        print("largest cap", e, p[e // 50], "at 51500", v)
    for cap, average in [(54450, "0.97115345334375"), (54500, "0.979396168625")]:
        total = 432 * prices[0][cap // 50] + 80 * prices[1][cap // 50]
        assert Fraction(total, 512 * 10**9) == Fraction(average)
        print("uniform cap, mixed price", cap, average)
    p = prices[-1]
    assert len(u) == 143100 // 50 + 1
    assert max(100000 * p[i] - 97332 * u[i] for i in range(len(u) - 1)) == 652466952
    assert Fraction(97332, 100000) + Fraction(652466952, 10**14) < Fraction(
        973327, 10**6
    )
    for cap, c, threshold in [
        (55000, 89486, 10894),
        (60000, 91391, 10668),
        (65000, 92552, 10534),
        (70000, 93505, 10427),
        (75000, 93714, 10403),
        (80000, 93886, 10384),
        (90000, 94544, 10312),
        (100000, 95383, 10221),
        (110000, 96936, 10058),
        (143050, 97332, 10017),
    ]:
        b = max(100000 * p[i] - c * u[i] for i in range(cap // 50 + 1))
        assert b + c * threshold * 100000 < 975000000 * 100000
        print("cap, slope, intercept, old price limit", cap, c, b, threshold)


if __name__ == "__main__":
    check()
