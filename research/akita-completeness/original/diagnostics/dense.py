import argparse
import random
import subprocess
from array import array
from itertools import combinations_with_replacement
from itertools import product as cartesian
from pathlib import Path
from tempfile import TemporaryDirectory

import physical
from polynomial import (
    Q,
    basis_on,
    divide,
    inverse,
    padded,
    product,
    reduced,
    solve,
    subtract,
)
from shared import _cells, _digest, _opening_change, _read

assert __debug__

ROWS = [
    (266, 722, 0, 8),
    (289, 1872, 5, 9),
    (311, 1403, 2, 10),
    (335, 380, 2, 10),
    (359, 2343, 0, 0),
    (383, 937, 1, 5),
    (404, 2175, 6, 6),
    (430, 1871, 0, 8),
    (453, 1820, 3, 7),
    (56, 2290, 2, 2),
    (174, 1513, 2, 2),
    (567, 2460, 4, 4),
    (755, 1516, 2, 2),
    (918, 2050, 0, 0),
    (1011, 2329, 2, 10),
    (11, 2076, 5, 1),
    (151, 2146, 2, 2),
    (570, 2274, 1, 5),
    (290, 2348, 7, 3),
    (523, 2284, 5, 1),
    (942, 1753, 4, 4),
    (989, 2399, 0, 8),
    (709, 1698, 6, 6),
    (733, 2511, 0, 8),
    (779, 1929, 5, 1),
    (594, 2524, 6, 6),
    (875, 1945, 5, 9),
    (806, 1612, 7, 3),
    (250, 1439, 7, 3),
    (89, 1564, 2, 2),
    (91, 2223, 7, 3),
    (164, 1756, 2, 2),
    (328, 1993, 1, 5),
    (400, 1762, 2, 2),
    (704, 2492, 0, 8),
    (217, 1538, 2, 2),
]
SHIFT = {
    67: 16,
    76: 24,
    77: 24,
    79: 16,
    80: 24,
    81: 32,
    82: 48,
    84: 40,
    89: 40,
    91: 8,
    95: 64,
    100: 24,
    104: 72,
}
FIRST = "ba5b7bffad39364051b76395601b1b3acca6156908b25c2ed2838b1b6d22ab8f"
PREFIX = "cfe23e47e46721a1f2adc1ea6f703c1858240bac6f4a38375daff158284e30f1"

THIRD = "19cbbb0cee24775daa1efcc1c2a0b6a95af29b7282df1f556f51890311e377f8"
STARTS = (0, 2, 4, 6, 10, 14, 18)


def pack(x):
    y = [0] * 128
    for i in range(16):
        y[i] = x[4 * i]
        y[i + 64] = x[4 * i + 64]
        for h in (1, 2, 3):
            a, b = x[4 * i + h], x[4 * i + 64 + 4 - h]
            y[16 * h + i] = a + b
            y[64 + 16 * (4 - h) + i] = b - a
    return y


def patterns():
    mid = [-7] * 36 + [(9 - j + 8) % 16 - 8 for j in range(1, 18)] + [-8] * 75
    for j in STARTS:
        mid[j] = -8
    return pack([-8] * 128), pack(mid)


def columns(work):
    x = _read(work / "prefix.i8", "b")
    y = _read(work / "third.i8", "b")

    def cell(row, j):
        start = (row * 1024 + j) * 128
        return x[start : start + 128]

    def pure(j):
        return all(
            cell(r, j).tolist() == [-8 if r == 25 else 0] * 128 for r in range(30)
        )

    assert (
        max(
            sum(sum(sorted(map(abs, cell(r, j)), reverse=True)[:31]) for r in range(30))
            for j in range(1024)
        )
        == 323
    )
    clean = {k for k in range(512) if pure(k) and pure(k + 512)}
    selected = [
        j for j in range(272, 512) if all(171 * (j - d) % 512 in clean for d in (0, 1))
    ]
    assert len(selected) == 74
    low, mid = patterns()
    for j in selected:
        for d, letters in enumerate([low, mid]):
            for k in (171 * (j - d) % 512, 171 * (j - d) % 512 + 512):
                t = 3 * k + d
                assert t % 512 == j and y[128 * t : 128 * (t + 1)].tolist() == letters
        assert all(3312 <= 512 * b + j < 5712 for b in range(6, 11))
        assert 512 * 11 + j >= 5904
    print("clean columns", len(selected), "response bound", 323, flush=True)


def fixture():
    u = array("I", [0]) * 5242880
    native = {}
    for g, s, k, h in ROWS:
        u[2048 * s + 256 * k] = 8**h
        native[g] = s
    for i, g in enumerate([*range(11), *range(12, 19)]):
        native[g] = 128 * (i + 2)
    assert len(native) == len(set(native.values())) == 54
    data = [len(native)]
    for g, s in native.items():
        assert 0 <= g < 1024 and 4 < s < 2560 and 128 ** (s % 5) < Q // 2
        data.extend([g, s, *physical.root_mask({512: 2, 768: 16}.get(s, 0))])
    for t, c, v in [
        (8, 232, 5),
        (16, 236, 2),
        (21, 246, 3),
        (32, 226, 0),
        (43, 224, 1),
        (50, 250, 2),
        (54, 234, 2),
    ]:
        u[2048 * c + 256 + t % 16] = sum(16**j for j in {2, v})
    value = (-8 * sum(16**j for j in range(8) if j != 2)) % Q
    for c in [239, 243, 225, 233, 237, 247, 229, 251, 252]:
        for i in range(
            1024 if c == 239 else 256 if c == 229 else 0, 1024 if c == 252 else 2048
        ):
            if i % 4 == 0 or i % 128 >= 64:
                u[2048 * c + i] = value
    for t, c, v in [
        (67, 235, 4),
        (72, 253, 5),
        (89, 227, 4),
        (97, 244, 1),
        (104, 242, 5),
    ]:
        for i in range(256, 2048, 256):
            u[2048 * c + i] = 16**v
            u[2048 * c + i + t] = 256
    for i in range(1024, 2048, 256):
        u[2048 * 245 + i] = 256
    for i in range(140):
        start = SHIFT.get(i, 0)
        taps = range(start, start + 31)
        signs = sum(1 << j for j in range(31) if j % 4 >= 2)
        if i == 135:
            pairs = STARTS
            taps = [t + j for t in pairs for j in (0, 1)] + list(range(36, 53))
            signs = sum(1 << j for j in range(1, 14, 2))
        data.extend(physical.later(physical.word_from_support(taps, signs)))
    return u, " ".join(map(str, data))


def replay(work, setup, request):
    (work / "setup.bin").write_bytes(setup.tobytes())
    out = subprocess.check_output([work / "trace"], input=request, cwd=work, text=True)
    print(out, end="", flush=True)
    assert _digest(work / "first.i8") == FIRST and _digest(work / "prefix.i8") == PREFIX
    return _read(work / "images.i64", "q")


def eliminate(rows, y):
    n = len(rows)
    a = [list(v) + [z] for v, z in zip(rows, y, strict=True)]
    for j in range(n):
        k = next(i for i in range(j, n) if a[i][j])
        a[k], a[j] = a[j], a[k]
        f = pow(a[j][j], -1, Q)
        a[j] = [b * f % Q for b in a[j]]
        for i in range(n):
            if i != j and a[i][j]:
                a[i] = [(b - a[i][j] * c) % Q for b, c in zip(a[i], a[j], strict=True)]
    return [r[-1] for r in a]


def directions(work):
    x = _read(work / "prefix.i8", "b")
    assert len(x) == 30 * 1024 * 128
    cells = _cells(x, 128)
    matrix = [cells[i : i + 1024] for i in range(0, len(cells), 1024)]
    fixed = set(_read(work / "fixed.i32", "i"))
    opening = {
        i: a
        for i, a in zip(
            _read(work / "es.i32", "i"),
            _cells(_read(work / "ed.i8", "b"), 256),
            strict=True,
        )
        if a
    }
    print(
        "directions",
        len(fixed),
        len(opening),
        max(map(len, opening.values())),
        flush=True,
    )
    assert len(opening) == 28 and all(len(a) <= 81 for a in opening.values())
    assert len(fixed) == 2710
    assert all(32 * t + j not in fixed for t in [12, 15] for j in range(2))
    assert all(not v or j // 2 in opening for j, v in enumerate(matrix[12]))
    other = matrix[:12] + matrix[13:]
    bases = [
        basis_on(
            matrix if b else other,
            [
                j
                for j in range(1024)
                if 1024 * b + j not in fixed and (b or j // 2 not in opening)
            ],
        )
        for b in range(10)
    ]
    return matrix, opening, bases, fixed


def lift(cert, images, target):
    matrix, opening, bases, fixed = cert
    rhs = [
        subtract(a, b)
        for a, b in zip(_cells(target, 128), _cells(images, 128), strict=True)
    ]
    delta = {}
    for band in range(1, 10):
        for j, col in solve(bases[band], rhs[band::10]).items():
            delta[1024 * band + j] = col
    i, j = 384, 480
    a, b = opening[i // 2], opening[j // 2]
    assert len(a) == len(b) == 81
    r = _opening_change(opening, delta)
    u = divide(product(inverse(a, b), r), b)[1]
    v, rem = divide(subtract(r, product(u, a)), b)
    assert not rem and len(v) <= 256

    def pair(z, w):
        return subtract(
            reduced(matrix[12][i], z[:128]), reduced(matrix[12][j], w[:128])
        )

    assert not matrix[12][i + 1] and not matrix[12][j + 1]
    columns = [padded(pair([0] * k + b, [0] * k + a)) for k in range(128)]
    left = subtract(rhs[120], pair(u, subtract([], v)))
    h = eliminate(list(zip(*columns, strict=True)), padded(left))
    for t, f in [
        (i, subtract(u, subtract([], product(h, b)))),
        (j, subtract(v, product(h, a))),
    ]:
        delta[t], delta[t + 1] = padded(f, 256)[:128], padded(f, 256)[128:]
    y = rhs[::10]
    for t, f in delta.items():
        if t < 1024:
            y = [
                subtract(c, reduced(row[t], f))
                for c, row in zip(y, matrix, strict=True)
            ]
    assert not y[12]
    extra = solve(bases[0], y[:12] + y[13:])
    assert not delta.keys() & extra.keys()
    delta.update(extra)
    assert not fixed & delta.keys()
    assert not _opening_change(opening, delta)
    return delta


def proposals(work, n, groups):
    physical.sample(work, n)
    rng = random.Random(386)

    def masks():
        return [v for _ in range(6) for v in physical.later(rng.getrandbits(129))]

    with (work / "sample.bin").open("ab") as out:
        for fixed_first in (True, False):
            for _ in range(groups):
                outer = masks()
                for _ in range(16):
                    inner = masks()
                    array("h", outer + inner if fixed_first else inner + outer).tofile(
                        out
                    )


def held_out(counts, size, threshold):
    total = 0
    for k in range(0, len(counts), size):
        group = counts[k : k + size]
        s = sum(group)
        total += sum(1 if s - v >= threshold else v for v in group)
    return total


def reduced_experiment():
    for law in combinations_with_replacement((0, 1, 2, 7), 4):
        for size in (2, 3, 4):
            sample = list(cartesian(law, repeat=size))
            sample_mass = size * len(sample)
            rejects = sample_mass * (4 - law.count(0)) // 4
            grouped = sample_mass * min(4, sum(law)) // 4
            clipped = sum(min(size, sum(block)) for block in sample)
            assert rejects <= clipped <= grouped
            for threshold in (1, size - 1, 2 * (size - 1)):
                predicted = sum(held_out(block, size, threshold) for block in sample)
                assert grouped <= predicted
                direct = sum(
                    (1 if sum(block[:-1]) >= threshold else block[-1])
                    for block in sample
                )
                assert predicted == size * direct


def report(work, n, groups):
    counts = _read(work / "counts.i32", "i")
    assert len(counts) == n + 32 * groups
    if n:
        sample = counts[:n]
        print(
            "iid",
            n,
            "overflow",
            sum(sample),
            "rejected",
            n - sample.count(0),
            "multiple",
            sum(v >= 2 for v in sample),
            "peak",
            max(sample),
        )
    if groups:
        for label, start in [("response", n), ("suffix", n + groups * 16)]:
            cell = counts[start : start + groups * 16]
            print(
                label,
                len(cell),
                "overflow",
                sum(cell),
                "rejected",
                len(cell) - cell.count(0),
            )
            for size in (1, 2, 4, 8, 16):
                clipped = sum(
                    min(size, sum(cell[k : k + size]))
                    for k in range(0, len(cell), size)
                )
                print("group", size, "clipped", clipped)
                if size > 1:
                    print(
                        "held out",
                        *[
                            held_out(cell, size, t)
                            for t in (1, size - 1, 2 * (size - 1))
                        ],
                    )


def run(work, n, groups):
    reduced_experiment()
    physical.build(
        physical.HERE.parent, work, Path(__file__).resolve().with_suffix(".cpp")
    )
    setup, request = fixture()
    images = replay(work, setup, request)
    cert = directions(work)
    rng = random.Random(387)
    target = [rng.randrange(Q) for _ in range(38400)]
    delta = lift(cert, images, target)
    if n or groups:
        proposals(work, n, groups)
    for t, z in delta.items():
        for j, v in enumerate(z):
            setup[128 * t + j] = (setup[128 * t + j] + v) % Q
    assert replay(work, setup, request).tolist() == target
    assert _digest(work / "third.i8") == THIRD
    columns(work)
    report(work, n, groups)
    print(
        "joint images",
        len(target) // 128,
        "third",
        _digest(work / "third.i8"),
        flush=True,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--samples", type=int, default=0)
    parser.add_argument("--groups", type=int, default=0)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        run(Path(tmp), args.samples, args.groups)
