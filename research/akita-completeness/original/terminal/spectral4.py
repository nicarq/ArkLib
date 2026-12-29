import sys
from math import comb, log
from pathlib import Path

from e4 import bigexp
from tilted4 import run

from terminal import F, Q, explow

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "uniform"))
import tilted

assert __debug__


def maxima():
    x = tilted.radial(127)[31]
    x.extend(x[-1] * 961 for _ in range(52))
    z = [1] + [0] * 179
    for i in range(5):
        z = [
            sum(comb(k, h) * x[h] * z[k - h] for h in range(k + 1)) for k in range(180)
        ]
    return F(40 * 128 * z[179], 2 ** (98 * 5) * 2910**179)


def signed():
    total = maxima()
    for n, caps in [
        (4, [2910, 5000, 5500, 6000, 6450, 6900, 7300, 7700, 7936]),
        (5, [2910, 5150, 5750, 6300, 6800, 7300, 7800, 8250, 8700, 9150, 9600, 9920]),
    ]:
        a = [0] + caps
        diff = [x - y for x, y in zip(caps, a)]
        assert diff == sorted(diff, reverse=True)
        assert caps[-1] == 64 * 31 * n
        assert 3 * caps[0] + F(caps[1], 2) <= 11350
        tr = F(1664 * sum(h * h for h in diff), 64 * 12152 * n)
        assert tr < 7600
        print(n, float(tr))
        for k in range(2, len(caps)):
            y = F(a[k], F("33.6"))
            z = n * k
            total += 40 * (n - 3) * comb(64, k) * F(Q, explow(y - z)) * (y / z) ** z
    print("total cost", -log(float(total)))
    assert total * bigexp(97) < Q


if __name__ == "__main__":
    signed()
    for step, T, L in [
        (96, 90, 18),
        (98, 92, 20),
        (100, 94, 22),
        (103, 97, 25),
        (106, 100, 27),
        (110, 104, 29),
    ]:
        run(step, T, L - 2, 94, 1320000, True)
        run(step, T, L, 92, 1310000, True)
