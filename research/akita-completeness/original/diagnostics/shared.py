"""Vary all 300 L2 images with one fixed request and identical earlier witnesses."""

import argparse
import random
import runpy
import subprocess
from array import array
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

import overflow
import physical
from polynomial import (
    Q,
    basis_on,
    divide,
    inverse,
    padded,
    polynomial,
    product,
    reduced,
    solve,
    subtract,
)

assert __debug__
HERE = Path(__file__).resolve().parent
ATOMS = [
    (35, 2136, 304),
    (198, 433, 611),
    (361, 2527, 960),
    (571, 184, 371),
    (734, 742, 222),
    (966, 191, 556),
    (990, 451, 1450),
    (35, 1862, 1654),
    (198, 202, 1736),
    (361, 1869, 921),
    (571, 1873, 1953),
    (734, 1535, 1398),
    (966, 1110, 414),
]


def _request():
    rng = random.Random(421)
    slots = sorted({s for g, s, h in ATOMS})
    blocks = sorted({g for g, s, h in ATOMS})
    assert len(slots) == len(ATOMS) == len({(g, s // 5, h) for g, s, h in ATOMS})
    assert {g % 128 for g in blocks} == {35, 59, 70, 94, 105}
    data = [len(slots), len(blocks), *slots]
    for g in blocks:
        letters = [(s, h) for b, s, h in ATOMS if b == g]
        data.extend([g, len(letters)])
        for s, h in letters:
            assert 4 < s < 2560 and 0 <= h < 2048 and 128 ** (s % 5) < Q // 2
            data.extend([slots.index(s), h, 1])
        data.extend(physical.root_mask(rng.getrandbits(128)))
    for _ in range(140):
        data.extend(physical.later(rng.getrandbits(129)))
    return " ".join(map(str, data))


def _read(path, code):
    out = array(code)
    out.frombytes(path.read_bytes())
    assert out.itemsize == {"i": 4, "q": 8, "I": 4, "b": 1}[code]
    return out


def _cells(data, width):
    assert len(data) % width == 0
    return [polynomial(data[i : i + width]) for i in range(0, len(data), width)]


def _directions(work):
    x = _cells(_read(work / "prefix.i8", "b"), 128)
    assert len(x) == 30 * 1024
    matrix = [x[r : r + 1024] for r in range(0, len(x), 1024)]
    fixed = set(_read(work / "reads.i32", "i")) | set(range(32))
    assert 194 not in fixed
    opening = dict(
        zip(
            _read(work / "slots.i32", "i"),
            _cells(_read(work / "opening.i8", "b"), 256),
            strict=True,
        )
    )
    assert max(opening) < 1760

    def available(b):
        for j in range(1024):
            slot = 64 * b + j // 16
            if slot in fixed:
                continue
            if b == 3 and any((slot * 8 + t) in opening for t in range(8)):
                continue
            yield j

    bases = [basis_on(matrix, available(b)) for b in range(10)]
    return matrix, opening, bases


def _opening_change(opening, delta):
    negative = []
    for i, v in opening.items():
        d = polynomial(delta.get(2 * i, [0] * 128) + delta.get(2 * i + 1, [0] * 128))
        negative = subtract(negative, product(d, v))
    return negative


def _restore_opening(opening, delta):
    i = 194 * 8
    r = _opening_change(opening, delta)
    v, w = opening[i], opening[i + 1]
    assert len(v) == len(w) == 256
    a = divide(product(inverse(v, w), r), w)[1]
    b, d = divide(subtract(r, product(v, a)), w)
    assert not d
    for j, u in enumerate([a, b]):
        for h in range(2):
            k = 2 * (i + j) + h
            assert k not in delta
            delta[k] = padded(u, 256)[128 * h : 128 * h + 128]
    assert not _opening_change(opening, delta)


def _solve(directions, targets, images):
    matrix, opening, bases = directions
    delta = {}
    rhs = [subtract(a, b) for a, b in zip(targets, images, strict=True)]
    assert len(rhs) == 300
    for band in [0, 1, 2, 4, 5, 6, 7, 8, 9, 3]:
        y = rhs[band::10]
        if band == 3:
            _restore_opening(opening, delta)
            for c, v in delta.items():
                if c // 1024 == 3:
                    y = [
                        subtract(a, reduced(m[c % 1024], v))
                        for a, m in zip(y, matrix, strict=True)
                    ]
        for j, h in solve(bases[band], y).items():
            assert 1024 * band + j not in delta
            delta[1024 * band + j] = h
    assert not _opening_change(opening, delta)
    return delta


def _adjust(work, setup, delta):
    out = array("I")
    for c, h in delta.items():
        assert len(h) == 128 and 0 <= c < 10240
        for j, v in enumerate(h):
            i = 128 * c + j
            out.extend([i, (setup[i] + v) % Q])
    with (work / "adjust.dat").open("wb") as f:
        out.tofile(f)


def _targets(pattern):
    rng = random.Random(77423)
    words = array("q")
    for _ in range(38400):
        if pattern == "zero":
            digits = [0] * 8
        elif pattern == "repeated":
            digits = [-8, -8, -7, -8, -8, -8, -8, -8]
        else:
            assert pattern == "varied"
            digits = [7 if rng.getrandbits(1) else -8 for _ in range(7)]
            digits.append(7 if rng.getrandbits(1) else -7)
        u = sum(a * 16**j for j, a in enumerate(digits))
        assert 7 * (16**8 - 1) // 15 - Q < u <= 7 * (16**8 - 1) // 15
        words.append(u % Q)
    return words


def _execute(work, request):
    out = subprocess.run(
        [work / "trace"],
        cwd=work,
        check=True,
        input=request,
        text=True,
        capture_output=True,
    )
    lines = out.stdout.splitlines()
    assert lines[:3] == ["L0 range -2 2", "L1 range -116 103", "L2 range -327 329"]
    return lines[3:]


def _digest(path):
    return sha256(path.read_bytes()).hexdigest()


def run(work, n):
    physical.build(HERE.parent, work, "shared.cpp")
    request = _request()
    _execute(work, request)
    witnesses = ("first.i8", "prefix.i8")
    frozen = [_digest(work / name) for name in witnesses]
    z = (work / "third.i8").read_bytes()[: 3312 * 128]
    assert frozen == [
        "414072eeb375ee545c72ac829f9a012edf779513d494c907de70977ea399e159",
        "1134e635757ffba23110e99d4394720a87fc05044ce56f03c917e4725329a84a",
    ]
    overflow.check(_read(work / "prefix.i8", "b"))
    print("earlier witnesses", *frozen, flush=True)
    directions = _directions(work)
    print("band ranks", *[len(b) for b in directions[2]], flush=True)
    images = _cells(_read(work / "images.i64", "q"), 128)
    setup = _read(work / "setup.u32", "I")
    if n:
        physical.sample(work, n)
    price = runpy.run_path(str(HERE.parent / "universal/l3retry.py"))
    cases = [
        (
            "zero",
            "e3cd35b00e7607c4a13479f80bf283a8a04d040117f7b9290cf88d5a19ac3f02",
            306556817,
            0,
        ),
        (
            "repeated",
            "f6564277b03e438fa444242cc142a3fc6ec0e2250396bdab3c1dd3f2d5115725",
            14337365815167,
            469,
        ),
        (
            "varied",
            "d50aaeb00dbd58786a56c4c1dba88c77310409dc50fb784b8a6a7f48b4b6e34e",
            7607922071201,
            2048,
        ),
    ]
    for pattern, expected, cap, rejections in cases:
        target = _targets(pattern)
        delta = _solve(directions, _cells(target, 128), images)
        _adjust(work, setup, delta)
        logs = _execute(work, request)
        assert frozen == [_digest(work / name) for name in witnesses]
        assert _read(work / "images.i64", "q") == target
        raw = (work / "third.i8").read_bytes()
        assert raw.startswith(z)
        profile = price["make_profile"](raw)
        result = price["measure"](profile)
        assert result["direct_cap"] == cap
        assert _digest(work / "third.i8") == expected
        if n == 2048:
            assert logs == [f"sample 2048 rejected {rejections}"]
        print(pattern, "direct with binary allowance", cap, *logs, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--samples", type=int, default=0)
    args = parser.parse_args()
    assert args.samples >= 0
    with TemporaryDirectory() as tmp:
        run(Path(tmp), args.samples)
