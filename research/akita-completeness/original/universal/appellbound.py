import sys
from math import comb, factorial
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import tiltedsource as t

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))
from certificate import P, cos_range

assert __debug__
MAX = 52
SCALE = t.SCALE


def pack(x, den):
    if x == 0:
        return 0, 0
    shift = x.bit_length() - den.bit_length() - 31
    while True:
        u = t.up(x << max(0, -shift), den << max(0, shift))
        if u >= 1 << 31:
            shift += 1
        elif u < 1 << 30:
            shift -= 1
        else:
            break
    assert x << max(0, -shift) <= u * den << max(0, shift)
    return u, shift


def appell(m, y, n):
    a = [1]
    for h in range(1, n + 1):
        a.append(y**h - sum(comb(h, i) * a[i] * m[h - i] for i in range(h)))
    return a


def letters():
    z = [2 * (i - 8) ** 2 - 43 for i in range(16)]
    m = [sum(y**h for y in z) for h in range(MAX + 1)]
    assert all(v % 16 == 0 for v in m)
    terms = [appell([v // 16 for v in m], y, MAX) for y in z]
    out = []
    for i in range(MAX + 1):
        for j in range(MAX + 1):
            v = [a[i] * a[j] for a in terms]
            row = []
            for h in range(16):
                up = down = 0
                for y, val in enumerate(v):
                    lo, hi = cos_range(y * h, 16)
                    up += max(val * lo, val * hi)
                    down += min(val * lo, val * hi)
                row.append(max(up, -down))
            out.append((row, 16 * P * factorial(i) * factorial(j)))
    return out


def encode():
    x = letters()
    yield MAX + 1
    yield len(t.blocks)
    for h, period in t.blocks.values():
        yield period
        step = 16 // h
        for phase in (0, 1):
            for row, den in x:
                n = sum(row[phase * (step // 2) :: step])
                if h == 16 and phase:
                    n = 0
                yield from pack(n, den)


def decode(output):
    lines = iter(output.splitlines())
    matrix = {}
    for r in t.blocks:
        for c in (1, 2, 3, 4, 6):
            vals = list(map(int, next(lines).split()))
            assert len(vals) == MAX * 2
            for i in range(MAX):
                m, e = vals[2 * i : 2 * i + 2]
                amount = t.up((factorial(i + 1) ** 2 * m) << max(0, e), 1 << max(0, -e))
                matrix[r, c, i + 1] = amount
    assert not list(lines)
    return matrix


def generate():
    with TemporaryDirectory() as work:
        exe = Path(work) / "bivariate"
        run(
            [
                "c++",
                "-std=c++20",
                "-O3",
                "-Wall",
                "-Wextra",
                "-Werror",
                str(Path(__file__).with_name("bivariate.cpp")),
                "-o",
                exe,
            ],
            check=True,
        )
        source = " ".join(map(str, encode()))
        proc = run([exe], check=True, text=True, input=source, capture_output=True)
        return decode(proc.stdout)
