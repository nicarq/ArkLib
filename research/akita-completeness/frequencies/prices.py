import sys
from fractions import Fraction as F
from math import ceil
from pathlib import Path

ROOT = Path.cwd().parents[1]
sys.path.insert(0, str(ROOT / "residualrank"))
import response as cost

g = cost.grid
Q = 2**32
q = Q - 99
HERE = Path(__file__).resolve().parent


def levels():
    rows = (HERE / "spectrum.log").read_text().splitlines()
    assert len(rows) == 16
    result = []
    for j in range(8):
        p, n, v = map(int, rows[j].split())
        k, unit, m = rows[8 + j].split()
        assert p == j == int(k) and unit == "milli" and n == q // 2
        assert int(m) == ceil(1000 * (F(2 * v, 2**46) + F(99 * 85, 2 * q)))
        result.append(F(224 * int(m), 400 * 1000))
    return result


def bound(band, weight, values):
    a, b, k, _ = g.polynomials(band)
    scale = cost.H / (1000 * weight)
    v = scale * sum(g.mass_at(a, x) for x in values)
    u = scale * sum(g.mass_at(b, x) for x in values)
    err = scale * k * sum(g.mass_at(g.ERROR, x) for x in values)
    return cost.base(v, v**2) + F(9, 5) * g.mass_at(g.SQUARE, u) + 7 * err


def bits(x):
    h = x.numerator.bit_length() - x.denominator.bit_length()
    return h if x < 2**h else h + 1


def report():
    values = levels()
    save = {}
    all_max = 0
    charge = 0
    count = window = 0
    for group, w in cost.ref.weights().items():
        if group.kind != "residual":
            continue
        count += 1
        for (band,) in group.options:
            key = (w, band)
            if key not in save:
                v = bound(band, w, values)
                print("weight", w, "band", band, "log2 bound", bits(v), "ceil", ceil(v))
                save[key] = v
        val = max(save[w, j] for (j,) in group.options)
        all_max = max(all_max, val)
        if 23 <= group.block <= 28:
            window += 1
            charge += 10 * w * val
    total = cost.EARLY * charge
    assert (count, window, len(save)) == (160, 36, 8)
    assert max(all_max, total) < 2**75 and 10**9 * total <= 25 * 2**100
    print(
        "max bits",
        bits(all_max),
        "all 36 weighted bits with rows and selection",
        bits(total),
    )
    for b in (98, 100, 101, 103, 105, 110, 115, 120, 125):
        print("bias bits", b, "ppb", ceil(10**9 * total / 2**b))


if __name__ == "__main__":
    report()
