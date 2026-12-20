"""Exact one-column charge with a widened first interval.

Run in a directory staged by slices/reconstruct.sh that also holds inputs.json
and the six .second files. Integer and rational arithmetic only.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "directl3"))
from direct import N, UNIT, F, abscissae, cache, ceil, certificates, json  # noqa: E402
from marginal import LEVELS, allowance, debit  # noqa: E402

BUFFERS = (10, 20, 40, 60, 80, 120)
KS = range(2, 15)


@cache
def buffered_slope(e, base, k, steps):
    """Fixed charge and rate when energies up to e+50*(steps+1) pay a flat price.

    LEVELS[start+i] prices energies in (e+50*i, e+50*(i+1)]. Such an energy has a gap
    above 50*i, so its penalty is at least abscissae(k)[i].
    """
    grid = abscissae(k)
    start = e // 50 + 1
    fixed = max(LEVELS[start + steps], base)
    num, den = 0, 1
    for i in range(steps + 1, len(LEVELS) - start):
        value = LEVELS[start + i] - fixed
        if value * den > num * grid[i]:
            num, den = value, grid[i]
    assert all((LEVELS[start + i] - fixed) * den <= num * grid[i]
               for i in range(steps + 1, len(LEVELS) - start))
    assert all(LEVELS[start + i] <= fixed for i in range(steps + 1))
    return fixed - base, F(num, den)


def buffered_debit(e, base, width, variance=12714):
    best, _ = debit(e, base, width, variance)
    for steps in BUFFERS:
        if e + 50 * (steps + 2) >= 50 * (len(LEVELS) - 1):
            break
        for k in KS:
            fixed, rate = buffered_slope(e, base, k, steps)
            best = min(best, fixed + ceil(rate * (UNIT * variance + k * width**4)))
    assert 0 <= best <= N * UNIT - base
    return best


def evaluate(name, cells, rows):
    plain = wide = 0
    for j, e, w in certificates(name, cells, rows):
        base = allowance(j)
        plain += debit(e, base, w)[0]
        wide += buffered_debit(e, base, w)
    assert wide <= plain
    print(name, ceil(F(plain, N)), ceil(F(wide, N)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    print("center plain buffered, in ppb of the price unit, allowance 49/100, width 1291")
    for e in range(46000, 56001, 1000):
        base = allowance(511)
        print(e, debit(e, base, 1291)[0], buffered_debit(e, base, 1291))
    print("center plain buffered, allowance 6/5, width 1408")
    for e in range(50000, 60001, 2000):
        base = allowance(0)
        print(e, debit(e, base, 1408)[0], buffered_debit(e, base, 1408))
    print("prefix plain buffered mean charge in ppb")
    for name, (cells, rows) in json.loads(Path("inputs.json").read_text()).items():
        evaluate(name, cells, rows)
