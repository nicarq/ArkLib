import random
from fractions import Fraction
from functools import cache
from pathlib import Path
from tempfile import TemporaryDirectory

import dense
import physical
from dense_law import BITS, check_transitions, known, lower, mul
from polynomial import Q
from shared import _digest, _read

assert __debug__


@cache
def mass(p, n):
    v = p
    for _ in range(n - 1):
        v = mul(v, p)
    return lower(v)


def columns():
    selected = {}
    for j in range(272, 368):
        cells = [512 * h + j for h in range(6, 11)]
        assert all(3312 <= c < 5712 for c in cells)
        planes = [divmod(c - 3312, 8) for c in cells]
        assert all(d == j % 8 for _, d in planes)
        if j % 8 != 2:
            selected[j] = [i for i, _ in planes]
    return selected


def exact():
    check_transitions()
    size = len(columns())
    low = dense.pack([-8] * 128)
    laws = [known(low, r) for r in range(128)]
    totals = []
    for n in (3, 4, 5):
        value = Fraction(sum(mass(p, n) for p in laws), 2**BITS)
        print(
            n, "rows, per column", value, "columns needed", 1 // value + 1, flush=True
        )
        totals.append(value)
    assert totals[1] * 512 < 1
    assert size == 84 and 83 * totals[2] < 1 and size * totals[2] > Fraction(201, 200)
    print("suffix lower bound", size * totals[2])


def choices():
    upper = 7 * (16**8 - 1) // 15
    smallest = -8 * (16**8 - 1) // 15
    words = [smallest + d * 256 for d in range(16)]
    assert words[0] <= upper - Q < words[1] and words[-1] <= upper
    return [x % Q for x in words[1:]]


def replay(work):
    physical.build(physical.HERE.parent, work, Path(dense.__file__).with_suffix(".cpp"))
    u, request = dense.fixture()
    original = dense.replay(work, u, request)
    cert = dense.directions(work)
    selected = columns()
    products = {i for ids in selected.values() for i in ids}
    assert len(products) == 60
    rng = random.Random(387)
    words = choices()
    target = [
        rng.choice(words) if i // 128 in products else rng.randrange(Q)
        for i in range(38400)
    ]
    delta = dense.lift(cert, original, target)
    for t, z in delta.items():
        for j, v in enumerate(z):
            u[128 * t + j] = (u[128 * t + j] + v) % Q
    assert dense.replay(work, u, request).tolist() == target
    dense.columns(work)
    x = _read(work / "third.i8", "b")
    for j in selected:
        for h in range(6, 11):
            k = 128 * (512 * h + j)
            assert x[k : k + 128].tolist() == dense.pack([-8] * 128)
    print(
        "constrained products",
        len(products),
        "free",
        300 - len(products),
        "third",
        _digest(work / "third.i8"),
    )
    assert len(words) * 2**28 < Q
    assert Fraction(len(words), Q) ** (128 * len(products)) < Fraction(1, 2**215040)


if __name__ == "__main__":
    exact()
    with TemporaryDirectory() as tmp:
        replay(Path(tmp))
