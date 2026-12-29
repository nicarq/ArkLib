import sys
from array import array
from pathlib import Path

from spectralbill import Q, fixed_charge, fixed_tests


def run(path):
    data = array("b", (path / "L3_n0_input.i8").read_bytes())
    assert len(data) == 755712
    e = [sum(x * x for x in data[i : i + 128]) for i in range(0, len(data), 128)]
    assert len(e) == 5904 and max(e[5712:]) <= 224
    return e


if __name__ == "__main__":
    tests = fixed_tests
    checks = list(map(fixed_charge, tests))
    for path in map(Path, sys.argv[1:]):
        data = {s: run(s) for s in path.iterdir() if (s / "L3_n0_input.i8").exists()}
        for test, check in zip(tests, checks):
            values = sorted((check(x), s.name) for s, x in data.items())
            print(
                path,
                test,
                len(values),
                sum(a <= Q(39, 40) for a, _ in values),
                *(str(round(float(a), 6)) + "=" + s for a, s in values[-4:]),
            )
