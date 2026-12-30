import random
import subprocess
from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory

import physical
from joint_masks import (
    _GROUPS,
    _LIMIT,
    _MOMENTS,
    _SCALE,
    _ceiling,
    _graph,
    _offsets,
    _rows,
)
from polynomial import Q
from shared import _digest, _read
from shift_budget import _prices

assert __debug__
_CAP = 129792
_K = 270
_PAIR = {64: 160, 128: 122}
_TABLE = (
    (936, 37500, 5082),
    (847, 34350, 3459),
    (758, 32050, 2545),
    (669, 30350, 1992),
    (569, 29050, 1636),
    (458, 28000, 1388),
    (347, 27100, 1197),
    (236, 26350, 1057),
)
_TRACES = (
    (
        1,
        2114,
        629248,
        638761679396,
        214013698216,
        18129037574,
        "ca3abfa8aef99c0c553acc29adb3002057a7a8524e32c00aa46a49cabc6da47c",
        "1dc32f9104b3caf239dee333a57f7df5f26d251a4ded69b20d78e656ae209c87",
    ),
    (
        640,
        3660,
        516096,
        848469497311,
        402912776039,
        36094654345,
        "73546d40aa397c897e2c8abf4a7ed30085c8513ab668562a9e14d7c9b842e594",
        "a099c6dd067e611d476b063b218b807d7f43d785d6f09fd3a603ae463889dd43",
    ),
    (
        1023,
        3779,
        742400,
        1280117498146,
        355411133060,
        46055986473,
        "a9e3def773d72259aaa068e9ec48ea015d921e0b5be3ba1096956a4cc1f9eef0",
        "76c7273ed4d6082f1564620f99058210873dee9d23e24fb532fd36b40d3fb32a",
    ),
)


def _moments():
    square, mul = _MOMENTS["square"], _MOMENTS["mul"]

    def four(p):
        v = [(x - 8) ** 2 - 22 for x in range(p, 16, 4)]
        powers = [sum(y**j for y in v) for j in range(2 * _K + 1)]
        assert all(y % 4 == 0 for y in powers)
        return square(square([y // 4 for y in powers]))

    even = [x + y for x, y in zip(four(0), four(2), strict=True)]
    assert all(y % 2 == 0 for y in even)
    a = [y // 2 for y in even]
    b = [x << j for j, x in enumerate(a)]
    v = square(square(square(mul(mul(a, b), square(b)))))[::2]
    assert v[:97] == _MOMENTS["law"](1, 2)
    density = F(2**32, Q) ** 4096
    for n in (2, 4, 8, 16, 32, 64, 128):
        v = square(v)
        if n in _PAIR:
            gap = F(_PAIR[n], 1000) ** 2 - F(1, 2**26)
            assert gap > 0
            assert density * v[_K] * 2**340 < (gap * n * _SCALE**2) ** _K
            print("mask pair", n, _PAIR[n], "power", _K)
    assert 512 * 511 * (F(1, 2**168) + F(2 * 65 * 44, 2**40959) + F(9, 2**170)) < F(
        1, 2**148
    )


def _coverage():
    costs = []
    claimed = set()
    cap = 0
    for a, b in _GROUPS:
        cap += (b - a) * _PAIR[b - a]
        if a == 960:
            assert [v for r, v in _rows(a, b)] == [v for r, v in _rows(0, 64)]
            continue
        late = [v for r, v in _rows(a, b) if v >= 65]
        assert len(late) == len({v % 11 for v in late})
        sizes = []
        for v in late:
            whole = {
                i
                for i in range(1024)
                if 256 * v <= 16768 + 11 * i and 16768 + 11 * (i + 1) <= 256 * (v + 1)
            }
            assert whole and not whole.intersection(claimed)
            claimed.update(whole)
            sizes.append(len(whole))
        costs.append(sum(sizes) - max(sizes))
    assert costs == [111, 89, 89, 89, 89, 100, 111, 111] and cap == _CAP
    for i, (active, z, u) in enumerate(_TABLE):
        assert 1025 - sum(sorted(costs)[: i + 1]) == active
        budget = _CAP + i * 128 * (1000 - min(_PAIR.values()))
        price = _ceiling([z // 50] * 512, budget, u * 10**6)
        assert price <= _LIMIT < _ceiling([z // 50 + 1] * 512, budget, u * 10**6)
        print(active, budget, z, u, price)


def _trace(work, rank, u, cap, lower, upper, total, pre, post):
    if rank == 1023:
        choices = [
            s for s in range(2560) if 256 * 20 <= 6 * s and 6 * s + 6 <= 256 * 44
        ]
    else:
        choices = list(range(rank))
    slots = [choices[i % len(choices)] for i in range(1024)]
    assert len(set(slots)) == rank
    assert len({315 * i % 1024 for i in range(1024)}) == 1024
    assert all(128 ** (s % 5) < Q // 2 for s in slots)
    rng = random.Random(2753)
    for count, bits, decode in (
        (1024, 128, physical.root_mask),
        (140, 129, physical.later),
    ):
        for _ in range(count):
            slots.extend(decode(rng.getrandbits(bits)))
    subprocess.run(
        [work / "trace"],
        cwd=work,
        input=" ".join(map(str, slots)),
        text=True,
        check=True,
    )
    assert _digest(work / "prefix.i8") == pre and _digest(work / "third.i8") == post
    x = _read(work / "prefix.i8", "b")
    y = _read(work / "third.i8", "b")
    e = [sum(j * j for j in y[i : i + 128]) for i in range(0, len(y), 128)]
    z = _offsets(e)
    assert _graph(x)[1] == cap
    high = set(sorted(range(512), key=z.__getitem__)[-(cap // 2000) :])
    value = sum(
        _prices(j >= 80)[v + ((28672 if j in high else 9856) + 49) // 50]
        for j, v in enumerate(z)
    )
    assert value == lower > _LIMIT
    assert _ceiling(z, _CAP, 10**6 * u) == upper <= _LIMIT
    rounded = sum(
        _prices(j >= 80)[
            v + (e[3 * (171 * j % 512)] + e[3 * (171 * j % 512 + 512)] + 49) // 50
        ]
        for j, v in enumerate(z)
    )
    actual = sum(
        _prices(j >= 80)[
            (224 * (80 <= j < 272) + sum(e[j + 3072 : 5712 : 512]) + 49) // 50
            + (sum(e[j:3072:512]) + 49) // 50
        ]
        for j in range(512)
    )
    assert actual == total <= rounded <= upper
    print(
        "native rank",
        rank,
        "graph lower",
        value,
        "pair upper",
        upper,
        "separate",
        rounded,
        "direct",
        actual,
        flush=True,
    )


if __name__ == "__main__":
    _moments()
    _coverage()
    with TemporaryDirectory() as folder:
        path = Path(folder)
        physical.build(physical.HERE.parent, path, Path(__file__).with_suffix(".cpp"))
        for trace in _TRACES:
            _trace(path, *trace)
