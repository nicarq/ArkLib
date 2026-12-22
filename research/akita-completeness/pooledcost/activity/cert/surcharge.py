from fractions import Fraction as F
from math import ceil
from pathlib import Path

import offers
from offers import COUNTS, END, FINAL, PAIRS, RATE, g


def absorbed(count):
    text = Path(offers.__file__).with_name("offers.log").read_text().splitlines()
    intercepts = [tuple(F(int(x), 10**10) for x in row.split()[5:]) for row in text[:5]]
    assert all(len(v) == len(PAIRS) for v in intercepts)
    choices = tuple(map(int, text[5].split()[3:]))
    assert len(choices) == 52
    penalties = []
    for i, k in enumerate(choices):
        lamb, scale = PAIRS[k]
        m, a = F(lamb, 100), F(scale, 10000)
        d = RATE - sum(n * vs[k] for n, vs in zip(COUNTS, intercepts)) / 512
        shift = count * (intercepts[4][k] - intercepts[1][k]) / 512
        for x in (F(i, 50), F(i + 1, 50)):
            assert d > a * x and g(x) * (d - a * x) >= m
        penalties.append(shift / (d - a * F(i + 1, 50)))
    m, a, d = FINAL
    assert g(END) * (d - a * END) >= m
    penalties.append(
        count * (intercepts[4][-1] - intercepts[1][-1]) / (512 * (d - a * END))
    )
    return max(penalties)


if __name__ == "__main__":
    for n in (8, 16, 24):
        print(n, absorbed(n), ceil(10**9 * absorbed(n)))
