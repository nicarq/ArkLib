import subprocess
import sys
from collections import Counter
from fractions import Fraction as Q
from itertools import accumulate
from math import factorial, log2
from pathlib import Path

from bankprice import compute
from drawrange import extrema
from rawface import eta, q
from replayspectral import run
from sorttile import tests
from spectralbill import fixed_tests

assert __debug__

GROUP = [14336, 26824, 36444, 45052, 53092, 60768, 68176, 75380]


def verify():
    bits = 178
    assert 9 + 7 * 8 == 65
    assert 30 * 4 == 120
    for b in range(4):
        assert sum(1 + (t % 4 != 0) for t in range(4 * b, 4 * b + 4)) == 7
    assert [4 * k for k in compute([1] * 8 + [2] * 24, bits, multiplier=1)] == GROUP
    diff = [x - y for x, y in zip(GROUP, [0] + GROUP[:-1], strict=True)]
    assert sorted(diff, reverse=True) == diff
    charge = 120 * (Q(65**2, q**8) + Q(2 * 255 * factorial(8), 2**bits) * eta**32)
    assert charge < Q(1, 2**146)
    extra = Q(1, 2**9) + Q(1, 2**10) + Q(1, 2**14)
    assert extra < Q(4, 1000)
    assert Q(967, 1000) + Q(4, 1000) + Q(1, 80) + Q(1, 128) < Q(992, 1000)
    print(GROUP, "opening bits", -log2(charge), "scaled extra", float(extra))


def replay(exe, folders):
    paths = sorted(
        p.resolve()
        for folder in folders
        for p in folder.glob("*/L2_n0_input.i8")
        if (p.parent / "L3_n0_input.i8").is_file()
    )
    assert paths
    data = subprocess.check_output([exe, *paths], text=True).splitlines()
    flags = Counter()
    values = []
    for path, line in zip(paths, data, strict=True):
        s, p = line.split(" ", 1)
        assert p == str(path) and len(s) == 30 and set(s) <= set("012")
        flags[s] += 1
        e = run(path.parent)
        cap = {i: GROUP if f == "1" else [0] * 8 for i, f in enumerate(s) if f in "12"}
        for r, c in cap.items():
            energies = sorted(e[3072 + 8 * r : 3080 + 8 * r], reverse=True)
            assert all(a <= b for a, b in zip(accumulate(energies), c, strict=True))
        scores = [n for f in (None, *fixed_tests) for n in tests(e, f, True, cap)]
        scores.extend(extrema(e, cap))
        values.append(scores)
    print(flags)
    for name, col in zip(
        ("0", "19", "126", "145", "90", "109", "174 best", "174 worst"),
        zip(*values, strict=True),
        strict=True,
    ):
        print(
            name,
            "max",
            float(max(col)),
            "pass",
            sum(v <= Q(39, 40) for v in col),
            len(col),
        )


if __name__ == "__main__":
    verify()
    if len(sys.argv) > 1:
        replay(Path(sys.argv[1]).resolve(), map(Path, sys.argv[2:]))
