import contextlib
import io
from fractions import Fraction
from itertools import product
from math import ceil, prod
from pathlib import Path

from independent import M, compare, loss


def exhaustive(columns, target, bins):
    width = max(1, ceil((target - sum(map(min, columns))) / bins))
    laws = []
    for col in columns:
        law = []
        for x, n in col.items():
            rem = (x - min(col)) % width
            law.extend([(x - rem, n * (width - rem)), (x - rem + width, n * rem)])
        laws.append(law)
    return sum(
        max(0, sum(x for x, _ in path) - target) * prod(n for _, n in path)
        for path in product(*laws)
    ) / (M * width) ** len(columns)


def dp_control():
    columns = [{2: 71, 3: M - 79, 4: 8}, {8: 11, 15: M - 11}, {5: M}]
    for num, bins in product(range(39, 73), (1, 2, 3, 4, 9)):
        z = Fraction(num, 3)
        actual = loss(columns, z, bins)
        unrounded = exhaustive(columns, z, 100)
        assert actual >= unrounded
        if z >= 24:
            assert actual == unrounded == 0
        else:
            assert actual == exhaustive(columns, z, bins)
    print("170 small distributions and thresholds matched full enumeration")


def log_control():
    lines = Path("verify.log").read_text().splitlines()
    assert len(lines) == 30
    with contextlib.redirect_stdout(io.StringIO()):
        for i, line in enumerate(lines):
            for j, token in enumerate(line.split()):
                if token.isdigit():
                    words = line.split()
                    words[j] = str(int(token) + 1)
                    bad = " ".join(words)
                    try:
                        compare([line], [bad])
                    except ValueError as exc:
                        assert exc.args == ((line, bad),)
                    else:
                        raise RuntimeError((i, j))
        try:
            compare(lines, lines[:-1])
        except ValueError as exc:
            assert "shorter" in str(exc)
        else:
            raise RuntimeError("Missing row accepted")
    print("Rejected all individual numeric edits and the missing row")


dp_control()
log_control()
