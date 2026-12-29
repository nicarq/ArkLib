import random
from fractions import Fraction as F
from math import prod
from pathlib import Path
from tempfile import TemporaryDirectory

import dense
import forced
import physical
from polynomial import Q
from shared import _digest, _read

assert __debug__


def _charges():
    words = forced.choices()
    groups = {i for ids in forced.columns().values() for i in ids}
    selected = sorted(128 * i + j for i in groups for j in range(128))
    assert len(selected) == 7680 and len(words) == 15
    assert not set(words).intersection((w + 1) % Q for w in words)
    reserve = F(1, 2**148)
    budget = F(245, 100 * 2**136)
    for rank in range(7):
        p = F(len(words), Q) ** rank
        assert (p > 2 * reserve) == (rank <= 5)
        assert (p <= reserve) == (rank >= 6)
        assert (p > budget) == (rank <= 4)
        print(
            "projected rank",
            rank,
            "total",
            30720 + rank,
            "event bits down",
            (p.denominator // p.numerator).bit_length() - 1,
        )
    assert F(len(words), Q) ** 10 > reserve * budget > F(len(words), Q) ** 11
    assert F(1, Q**7675) < F(1, 2**245599)
    assert F(len(words), Q) ** 11 / reserve < F(1, 2**161)
    return selected, words


def _rank_five(work):
    selected, words = _charges()
    physical.build(physical.HERE.parent, work, Path(dense.__file__).with_suffix(".cpp"))
    tape, request = dense.fixture()
    images = dense.replay(work, tape, request)
    cert = dense.directions(work)
    rng = random.Random(387)
    target = [rng.randrange(Q) for _ in range(38400)]
    near = [7 * 256] * 4 + [14 * 256]
    shifted = [256 * n for n in (7, 7, 7, 11, 14)]
    for i in selected:
        target[i] = words[0]
    for shifts, expected in [
        ([0] * 5, 15**5),
        (near, 4096),
        (shifted, 2048),
        ([0] * 4 + [1], 0),
    ]:
        count = prod(sum((w + c) % Q in words for w in words) for c in shifts)
        assert count == expected
        if count == 4096:
            ratio = F(count * 2**148, Q**5)
            assert 1 < ratio < 1 + F(116, 10**9)
        if count == 2048:
            mass = F(count, Q**5)
            assert F(1, 2**149) < mass < F(1, 2**148)
            assert F(99, 100) * 149 < 148
        for i, c in zip(selected[-5:], shifts, strict=True):
            target[i] = (words[0] + c) % Q
        for t, z in dense.lift(cert, images, target).items():
            for j, v in enumerate(z):
                tape[128 * t + j] = (tape[128 * t + j] + v) % Q
        images = dense.replay(work, tape, request)
        assert images.tolist() == target
        dense.columns(work)
        x = _read(work / "third.i8", "b")
        matches = 0
        for j in forced.columns():
            for h in range(6, 11):
                k = 128 * (512 * h + j)
                matches += x[k : k + 128].tolist() == dense.pack([-8] * 128)
        assert (matches == 420) == (count > 0)
        print(
            "shifted words",
            shifts,
            "choices",
            count,
            "matched cells",
            matches,
            "third",
            _digest(work / "third.i8"),
            flush=True,
        )


if __name__ == "__main__":
    forced.exact()
    with TemporaryDirectory() as tmp:
        _rank_five(Path(tmp))
