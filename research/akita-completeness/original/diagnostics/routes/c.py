import hashlib
import shutil
import struct
import sys
import tempfile
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path

_study = Path(__file__).resolve().parents[3]
sys.path[:0] = [str(_study / d) for d in ("reachability", "independent")]
import audit
import forward
from history import gram
from prefix import ZERO, golay, pack, unpack


def _images(columns, occupied):
    excluded = {(2 * j + bit) % 256 for j in columns for bit in range(2)}
    groups = defaultdict(list)
    for j in range(256):
        if j in excluded:
            continue
        indices = tuple(
            i for i in (j - 84, j + 172, j + 428)
            if 0 <= i < 672 and i % 7 < 6 and i not in occupied and i + 672 not in occupied
        )
        if indices:
            groups[tuple((i + 84) // 256 for i in indices)].append(indices)

    a, b = golay()
    c, d = tuple(-x for x in reversed(b)), a[::-1]
    patterns = ((a, b, a, b), (c, d, c, d), (a, b, tuple(-x for x in a), tuple(-x for x in b)))
    image = [ZERO] * 672
    for rows, group in groups.items():
        width = 4 if len(rows) == 3 else 2
        for k, indices in enumerate(group[:len(group) // width * width]):
            for row, i in enumerate(indices):
                word = patterns[row][k % width]
                packed = tuple(15 * s * x for s in (1, 2, 2, -2, 1, 0, 0, 0) for x in word)
                image[i] = unpack(packed)
                assert pack(image[i]) == packed and set(map(abs, image[i])) == {15}
    assert sum(v != ZERO for v in image) == 502
    return image


def _replay(coins):
    with tempfile.TemporaryDirectory() as tmp:
        audit.P = Path(tmp)
        for name in ("model.rs", "sources/akita-types/src/field_reduction.rs"):
            target = audit.P / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(_study / "independent" / name, target)
        return audit.replay(coins)


def _average_bound():
    t = Fraction(10017, 10000)
    b1, b2 = (sum(t**(j * x**2) for x in range(-16, 16)) / 32 for j in (1, 2))
    cutoff = 13600000
    assert forward.Q // 2 + 16 * (32**6 - 1) // 31 < 3 * 32**6
    assert cutoff - 12288 * 7 >= 3072 * 4399
    factor = Fraction(2**32, forward.Q)**4 * b1**6 * b2**18 / t**4399
    assert factor < Fraction(508, 1000)
    energy = cutoff + 24 * 57344 + 192 * 224
    assert 31 * energy <= 776026197
    p = Fraction(9927, 10000) * (1 - Fraction(213, 10**6) - Fraction(31 * energy, 776026197))
    assert p > Fraction(3968, 10000)
    bound = Fraction(508, 1000)**3072 + Fraction(6032, 10000)**4096
    assert bound < Fraction(1, 2**2986)
    print("conditional mean L4 exhaustion < 2^-2986")


def _main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    coins = audit.read("reachability/coins.json")
    trace, old, source, observed = _replay(coins)
    assert trace.splitlines() == audit.read("independent/verified.json")["trace"]
    assert hashlib.sha256(old).hexdigest() == "03fb07d4d5a45cab9f5e388b7fc481e148644ec36d84028a4a2e3d343a1f9933"
    cells = list(struct.iter_unpack("128b", source))
    live = [(i // 512, i % 512, v) for i, v in enumerate(cells) if any(v)]
    assert [b for b, _, _ in live] == list(range(12))
    columns = {j for _, j, _ in live}
    assert 0 not in columns and len(columns) == 12
    assert 31 * max(abs(x) for _, _, v in live for x in v) <= 495

    tape = {int(k): x for k, x in coins["setup"].items()}
    occupied = {k // 128 for k in tape}
    changed = {512 * r + j for j in columns for r in range(8)}
    assert changed <= occupied and changed.isdisjoint(observed)
    coins["setup"] = {k: v for k, v in tape.items() if k // 128 not in changed}
    empty_trace, empty, unchanged, _ = _replay(coins)
    assert unchanged == source and empty_trace.splitlines()[:3] == trace.splitlines()[:3]
    assert empty[:131072 * 2] == old[:131072 * 2] and not any(empty[131072 * 2:])
    assert empty_trace.splitlines()[3].endswith("nonzero-B 0")
    multiplicity = Counter((2 * j + bit) % 256 for j in columns for bit in range(2))
    assert max(multiplicity.values()) == 2 and multiplicity.total() == 24
    assert 2 * 31 * 32 <= 2015
    assert 2 * 13**2 * 24 * 224 * 16**2 == 465174528 < 776026197
    print("empty images", multiplicity.total(), "cells, maximum overlap", max(multiplicity.values()))

    image = _images(columns, occupied)
    for b, j, v in live:
        inv = forward.solved_inverse(v)
        for r in range(8):
            i = 7 * (8 * b + r)
            values = tuple(
                sum(x * 32**t for t, x in enumerate(digits))
                for digits in zip(*image[i:i + 7], strict=True)
            )
            assert max(map(abs, values)) <= forward.Q // 2
            product = forward.product(inv, values)
            for k, value in enumerate(product):
                tape[(512 * r + j) * 128 + k] = value
    coins["setup"] = {k: v for k, v in tape.items() if v}
    new_trace, known, actual, _ = _replay(coins)
    assert actual == source and new_trace.splitlines()[:3] == trace.splitlines()[:3]
    assert new_trace.splitlines()[3].endswith("nonzero-B 0")
    assert known[:141824 * 2] == old[:141824 * 2]
    assert not any(known[131072 * 2:141824 * 2])
    cells = list(struct.iter_unpack("<128h", known))
    assert cells[1108:] == [pack(v) for v in image]
    rows = [cells[256 * i:256 * (i + 1)] for i in (4, 5, 6)]
    rows[-1] += [ZERO] * (256 - len(rows[-1]))
    assert all(row[(2 * j + bit) % 256] == ZERO for row in rows for j in columns for bit in range(2))
    assert gram(rows, 128) == (0, 0)
    energies = [sum(x**2 for v in row for x in v) for row in rows]
    assert sum(energies) == 502 * 50400
    assert 31 * sum(energies) > 776026197
    print("row energies", energies)
    print("projected energy", 31 * sum(energies), "cap", 776026197)
    _average_bound()


if __name__ == "__main__":
    _main()
