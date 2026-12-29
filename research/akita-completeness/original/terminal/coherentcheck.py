import sys
from pathlib import Path

from coherent import F, P, ceil, higher, ordinary, pp, raw


def calculate(rare, hi, i, z):
    step = 60 if hi else P.steps[i]
    d = min(7, i if i < 9 else i - 3)
    t = F(ceil(raw(step, P.m.maxj[d], 1)[0] * 10**13), 10**7)
    n = 0 if i == 8 else 1 + (i >= 9)
    g = F(55 if hi else P.gamma[i], 100)
    q = 20 if rare else 23
    total = 0
    old = pp.rates, pp.Y
    try:
        pp.Y = 51
        for j in (0, 2):
            pp.rates = [
                (a * F(z[j + 1], 1000), b * (1 - n * g / 12)) for a, b in old[0]
            ]
            total += F(z[j], 1000) + pp.leading(t, q)
    finally:
        pp.rates, pp.Y = old
    return total / 2, (higher if hi else ordinary)[i] + 15 * (1 - rare)


if __name__ == "__main__":
    data = {}
    assert len(sys.argv) > 1
    for name in sys.argv[1:]:
        seen = set()
        for line in Path(name).read_text().splitlines():
            r, h, i, *arr = map(int, line.split())
            assert (
                r in (0, 1)
                and h in (0, 1)
                and 1 <= i <= (8 if h else 10)
                and len(arr) == 4
            )
            assert (r, h, i) not in seen
            seen.add((r, h, i))
            data[r, h, i] = list(map(max, arr, data.get((r, h, i), arr)))
        assert len(seen) == 36
    assert len(data) == 36
    for key, z in data.items():
        m, b = calculate(*key, z)
        assert m <= b
        print(*key, *z, round(float(m), 4), round(float(b - m), 4), flush=True)
