import functools
import subprocess
import sys
from pathlib import Path

from bounds4 import bound, read


@functools.cache
def support(raw):
    return bound(tuple(raw))


def diagnostic(d):
    mask = d / "L3_n0_mask"
    gram = (
        subprocess.check_output(["./mean", d / "L3_n0_input.i8", mask]).decode().split()
    )
    vals = list(map(float, gram))
    V, L, lo, U, Dg, F0 = vals[:6]
    D, Dt = support(tuple(read(mask)))
    gap = min(
        x - y for x, y in zip(vals[6:], [0.31, 0.53, 0.68, 0.80, 0.90, 0.96, 0.99])
    )
    common = D <= 11000 and Dt <= 5500 and gap >= 0
    a = (
        common
        and V <= 615e6
        and L <= 5.7e6
        and lo >= 10.4e6
        and U <= 7e5
        and Dg <= 53000
        and F0 <= 3.5e6
    )
    b = (
        common
        and V <= 616e6
        and L <= 6e6
        and lo >= 9.5e6
        and U <= 8e5
        and Dg <= 55000
        and F0 <= 3.6e6
    )
    c = b and L <= 5.9e6
    print(
        d.name,
        int(a),
        int(b),
        int(c),
        *[round(x) for x in [V, L, lo, U, Dg, F0, D, Dt]],
        round(gap, 6),
        flush=True,
    )


if __name__ == "__main__":
    for d in sys.argv[1:]:
        diagnostic(Path(d))
