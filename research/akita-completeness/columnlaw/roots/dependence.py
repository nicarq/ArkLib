"""Within-column dependence of the T2 image cells at built prefixes.

Run in the WORK directory of run.sh: python3 -B dependence.py NAME...
Measurement on one history per name, pooled over columns, not a law.

Column j holds cells i, i+512, ... with i=(j-3312) mod 512 among 2400 cells.
For each prefix it reports the share of zero cells, the Pearson correlation of
cells 512 apart in the same column against cells one apart in different
columns, and the variance ratio Var(column sum)/(k Var(cell)) for the
five-cell columns, which is near 1 for independent cells and near 5 for
comonotone cells. It also counts columns holding two equal nonzero cells.
"""
from pathlib import Path
import statistics
import sys


def corr(pairs):
    xs, ys = zip(*pairs)
    mx, my = statistics.fmean(xs), statistics.fmean(ys)
    sx = sum((x-mx)**2 for x in xs)
    sy = sum((y-my)**2 for y in ys)
    if not sx or not sy:
        return float("nan")
    return sum((x-mx)*(y-my) for x, y in pairs)/(sx*sy)**.5


def report(name):
    cells = [int(x) for x in Path(name+".images").read_text().split()]
    assert len(cells) == 2400
    same = [(cells[i], cells[i+512]) for i in range(2400-512)]
    other = [(cells[i], cells[i+1]) for i in range(2399) if (i+1) % 512 != i % 512]
    var = statistics.pvariance(cells)
    sums = [sum(cells[i::512]) for i in range(2400-2048)]
    ratio = statistics.pvariance(sums)/(5*var) if var else float("nan")
    equal = sum(1 for i in range(512)
                if len({c for c in cells[i::512] if c}) < len([c for c in cells[i::512] if c]))
    zero = sum(1 for c in cells if c == 0)
    print(f"{name:20s} zero cells {zero:4d} mean {statistics.fmean(cells):7.1f} sd {var**.5:6.1f} | "
          f"corr same column {corr(same):+.3f} adjacent {corr(other):+.3f} | "
          f"variance ratio five-cell columns {ratio:.2f} | columns with equal nonzero cells {equal}")


if __name__ == "__main__":
    for name in sys.argv[1:]:
        report(name)
