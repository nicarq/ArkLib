from collections import Counter
from fractions import Fraction
from itertools import chain, product
from pathlib import Path
from tempfile import TemporaryDirectory

import dense
import joint_entropy as joint
import physical
import shift_replay
from polynomial import Q
from shared import _read

assert __debug__
_TESTS = [
    (4, 31, 95659),
    (8, 62, 76628),
    (10, 72, 68501),
    (12, 75, 63382),
    (14, 75, 61125),
]
_WEIGHTS = [1 if i % 4 == 0 else 2 for i in range(128)]


def _digit(x):
    return (x + 8) % 16 - 8


def _certify():
    for slope, k, cut in _TESTS:

        def letter(x, slope=slope):
            return max(_digit(x + t) ** 2 - slope * abs(t) for t in range(-8, 8))

        def mgf(w, k=k, letter=letter):
            return max(
                sum(
                    (k + 1) ** (w * letter(i)) * k ** (w * (64 - letter(i)))
                    for i in range(j, 16, 2)
                )
                for j in (0, 1)
            )

        left = (mgf(1) ** 256 * mgf(2) ** 768) << (216 + 32 * 128)
        right = Q**128 * 8**1024 * (k + 1) ** cut * k ** (114688 - cut)
        assert left < right and left * (k + 1) > right * k
    rho = Fraction(1 << 32, Q)
    source = Fraction(1, 2**320) + 1744 * (1 + len(_TESTS)) * rho**128 / 2**184
    assert source + Fraction(1, 2**268) + (
        7 * rho**2560 + 3 * rho**38400
    ) / 2**176 < Fraction(1, 2**160)
    print("response bounds", _TESTS)


def _small():
    pairs = Counter()
    for a, b in product(range(16), repeat=2):
        x, y = a + b, b - a
        for sign in (-1, 1):
            r, s = (x + 2 * sign * y) % 16, (y - 2 * sign * x) % 16
            pairs[sign, r % 2, r, s] += 1
    assert len(pairs) == 256 and set(pairs.values()) == {2}
    assert all(r % 2 == s % 2 for _, _, r, s in pairs)
    for z, t, a in product(range(16), repeat=3):
        assert _digit(z + t) == _digit(z + a + _digit(t - a))
    assert Counter(_WEIGHTS) == {1: 32, 2: 96}


def _unpack(cell):
    v = [0] * 128
    for i in range(16):
        v[4 * i], v[4 * i + 64] = cell[i], cell[i + 64]
        for j in (1, 2, 3):
            s, d = cell[16 * j + i], cell[64 + 16 * (4 - j) + i]
            v[4 * i + j], v[4 * i + 64 + 4 - j] = (s - d) // 2, (s + d) // 2
    assert dense.pack(v) == list(cell) and min(v) >= -8 and max(v) <= 7
    return v


def _distance(source, target, taps):
    z = [0] * 128
    for j, m in taps:
        for i, v in enumerate(source):
            z[(i + j) % 128] += m * v * (1 if i + j < 128 else -1)
    counts = Counter()
    for u, v, w in zip(target, z, _WEIGHTS, strict=True):
        counts[(u - v) % 16] += w
    return min(
        sum(n * abs(_digit(t - a)) for t, n in counts.items()) for a in range(16)
    )


def _packets():
    packets = []
    for start in range(15808, 15808 + 109 * 128, 16):
        for a in (0, 1):
            packet = [start + a + 2 * i for i in range(8)]
            assert packet[0] // 1024 == packet[-1] // 1024
            packets.append(packet)
    assert len(packets) == 1744 and len(set(chain.from_iterable(packets))) == 109 * 128
    return packets


def _inspect(name, work, request):
    raw = _read(work / "prefix.i8", "b")
    third = _read(work / "third.i8", "b")
    low = [_unpack(third[384 * k : 384 * k + 128]) for k in range(1024)]
    flat = list(map(int, request.split()[-30 * 128 :]))
    taps = [
        [(j, m) for j, m in enumerate(flat[i : i + 128]) if m]
        for i in range(0, len(flat), 128)
    ]
    assert all(len(row) == 31 and all(abs(v) == 1 for _, v in row) for row in taps)
    scores = []
    surplus = []
    for packet in _packets():
        cells = [raw[128 * k : 128 * k + 128] for k in packet]
        if not any(any(x) for x in cells):
            continue
        scores.append(sum(joint._score(1)[sum(v * v for v in x)] for x in cells))
        energy = sum(
            sum(w * v * v for w, v in zip(_WEIGHTS, low[k % 1024], strict=True))
            for k in packet
        )
        distance = sum(
            _distance(x, low[k % 1024], taps[k // 1024])
            for k, x in zip(packet, cells, strict=True)
        )
        cap = min([114688] + [t - 1 + s * distance for s, _, t in _TESTS])
        surplus.append(energy - cap)
    print(
        name,
        "active",
        len(scores),
        "max source score",
        max(scores),
        "transport excess",
        max(surplus),
        "violations",
        sum(v > 0 for v in surplus),
    )
    return max(scores), max(surplus)


if __name__ == "__main__":
    _certify()
    _small()
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        physical.build(
            physical.HERE.parent, work, Path(dense.__file__).with_suffix(".cpp")
        )
        for name, make, run in [
            ("dense", dense.fixture, dense.replay),
            ("shift", shift_replay._fixture, shift_replay._trace),
        ]:
            tape, req = make()
            run(work, tape, req)
            assert (
                _inspect(name, work, req)
                == {
                    "dense": (2142, 42300),
                    "shift": (0, -24719),
                }[name]
            )
