from collections import Counter
from fractions import Fraction as F
from math import comb, factorial
from pathlib import Path
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory

import physical
from polynomial import Q
from shared import _read

assert __debug__
_ROWS = (6, 9, 15, 21)
_SITES = (2, 3, 514, 515)
_INTERVALS = (*range(17, 32), *range(57, 64))
_FLIPS = (20, 24, 28, 60)


def _native():
    result = {}
    for r in _ROWS:
        for j, v in [(0, 4), (6, 32), (96, 4)]:
            s, rem = divmod(256 * r + j, 6)
            assert rem == 0 and 5 <= s < 2560
            result[s] = [v if (i % 4 == 0) == (r in (6, 9)) else 0 for i in range(2048)]
    assert len(result) == 12
    for slot in {s // 5 for s in result}:
        for i in range(2048):
            digits = [
                result[s][i] if s in result else 0
                for s in range(5 * slot, 5 * slot + 5)
            ]
            value = sum(x * 128**j for j, x in enumerate(digits))
            assert value < Q // 2
            for x in digits:
                assert (value + 64) % 128 - 64 == x
                value = (value + 64) // 128
    return result


def _layout():
    active = {6 * s + j for s in _native() for j in range(6)}
    active.update(range(16768 + 11 * 6, 16768 + 11 * 7))
    suffix = set()

    def add(start, n):
        suffix.update(range(start, start + n))

    add(2816, 22528)
    add(25344, 2816)
    for k in range(32):
        add(50688 + 2048 * k, 256)
    add(124416, 1408)
    add(127232, 4096)
    add(135424, 704)
    assert 135424 + 1408 == 57546368 - 28032 * 2048
    active.update(28032 + k // 2048 for k in suffix)
    rows = {c // 256 for c in active}
    assert rows == {*_ROWS, 65, 109}
    assert 51 * 32 <= 1755 and 4 * 31 * len(rows) <= 1911
    for t in _SITES:
        for r in rows:
            for start, n in [(12288 + 32 * r, 32), (15808 + 128 * r, 128)]:
                assert (t - start) % 1024 >= n
        if t >= 192:
            assert 432 <= t < 688 and (t - 432) % 8 in (2, 3)
            assert all(not 27 <= r < 55 for r in rows)
        for b in range(12):
            j, off = divmod(1024 * b + t, 48)
            plane = off // 16
            sources = {c // 256 for c in active if c % 256 == j}
            if not sources:
                continue
            if j in (0, 96):
                assert (
                    sources == set(_ROWS) and plane == 0 and b == (0 if t < 512 else 4)
                )
            elif j == 10:
                assert sources == set(_ROWS) and plane == 2
            elif j in (160, 181, 192):
                assert sources == {109}
                for i in range(128 * (off % 16), 128 * (off % 16 + 1)):
                    assert all(
                        (j - 128) * 2048 + (i - 16 * k) % 2048 not in suffix
                        for k in (0, *range(64, 126))
                    )
            else:
                assert (j, sources) in [
                    (138, {109}),
                    (170, {109}),
                    (202, {65}),
                ] and plane == 2
    assert {c // 256 for c in active if c % 256 == 7} == set(_ROWS)
    cells = {48 * (c % 256) + k for c in active for k in range(48)}
    for r in rows:
        cells.update(range(12288 + 32 * r, 12288 + 32 * (r + 1)))
        cells.update(range(15808 + 128 * r, 15808 + 128 * (r + 1)))
    cells.update(range(29888, 30536))
    assert max(Counter(c % 1024 for c in cells).values()) == 8
    assert {c // 1024 for c in cells} == {
        0,
        4,
        6,
        7,
        8,
        9,
        12,
        14,
        15,
        16,
        17,
        18,
        23,
        29,
    }


def _counts():
    assert comb(126, 31) < 2**98
    rest = 126 - len(_INTERVALS) - 25

    def ways(n, parity):
        return sum(comb(25, k) * comb(rest, 31 - n - k) for k in range(parity, 26, 2))

    num = ways(0, 0) ** 3 * ways(4, 1)
    low = F(num, 2 ** (4 * 98 + 2))
    balanced = 1 - 32 * F(sum(comb(31, k) for k in range(27, 32)), 2**31)
    earlier = low * F(comb(63, 31), 2**98) * balanced
    assert earlier > F(1, 2**91)
    squares = [
        sum(comb(31, k) * ((a + k + 8) % 16 - 8) ** 2 for k in range(32))
        for a in range(16)
    ]
    assert min(squares) > 7 * 2**31
    assert 4 * 224 * 64 + 1007 > 1167 * 50
    event = F(7 * 224 - 1006, 224 * 64 - 1006)
    t = F(1912**2, 2 * 8 * 31 * 16**2)
    fail = F(2**18, sum(t**k / factorial(k) for k in range(64)))
    assert fail < F(1, 2**20)
    assert event - fail > F(1, 24)
    print("earlier mass above 2^-91, conditional pair hit on passage above 1/24")
    return earlier, event - fail


def _signed(m, k):
    return 2 * sum(m[: k + 1]) - sum(m)


def _fixture():
    rng = Random(452)
    slots = _native()
    root = physical.root_mask(rng.getrandbits(128))
    masks = [physical.later(rng.getrandbits(129)) for _ in range(140)]
    free = [k for k in range(126) if k not in _INTERVALS]
    for r, s in [(6, 9), (15, 21)]:
        goal = 2 if r == 6 else 0
        while True:
            for i in (r, s):
                taps = list(_FLIPS) if i == 21 else []
                taps.extend(rng.sample(free, 31 - len(taps)))
                masks[i] = physical.later(
                    physical.word_from_support(taps, rng.getrandbits(31))
                )
            if all(
                (_signed(masks[r], k) + _signed(masks[s], k)) % 4 == goal
                for k in [16, 56]
            ):
                break
        for k in (*range(16, 32), *range(56, 64)):
            want = 2 if r == 6 or k % 8 >= 4 else 0
            assert (_signed(masks[r], k) + _signed(masks[s], k)) % 4 == want
    support = rng.sample([0, *range(64, 126)], 31)
    masks[109] = physical.later(
        physical.word_from_support(support, rng.getrandbits(31))
    )
    for i in (65, 109):
        assert all(_signed(masks[i], k) >= -21 for k in range(16, 32))
    data = [
        *slots,
        *(x for a in slots.values() for x in a),
        *root,
        *(v for m in masks for v in m),
    ]
    return " ".join(map(str, data))


def _replay(work):
    physical.build(physical.HERE.parent, work, Path(__file__).with_suffix(".cpp"))
    run([work / "trace"], input=_fixture(), text=True, cwd=work, check=True)
    x = _read(work / "prefix.i8", "b")
    for t in (*_SITES, 343):
        for r in range(30):
            if t == 343 and r != 0:
                continue
            start = (1024 * r + t) * 128
            assert (
                x[start : start + 128].tolist()
                == [-8 if r == (4 if t >= 512 else 0) else 0] * 128
            )
    y = _read(work / "third.i8", "b")
    energies = [sum(v * v for v in y[k : k + 128]) for k in range(0, len(y), 128)]
    assert len(energies) == 5904
    for j in (6, 9):
        assert sum(energies[i] for i in range(j, 3072, 512) if i % 3 == 0) == 28672
    pair = [sum(energies[j:3072:512]) for j in (6, 9)]
    assert pair == [32833, 32478]
    print("replayed columns 6 and 9", pair)
    return energies


if __name__ == "__main__":
    _layout()
    _counts()
    with TemporaryDirectory() as tmp:
        _replay(Path(tmp))
