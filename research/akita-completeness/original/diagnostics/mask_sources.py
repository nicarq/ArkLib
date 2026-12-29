from collections import Counter
from fractions import Fraction as F
from math import comb, factorial
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import dense
import physical
from mask_moment import _DENSITY, _mass
from polynomial import Q
from shared import _read

assert __debug__


def _add(hist, start, length):
    for i in range(start, start + length):
        hist[i % len(hist)] += 1


def _source(hist, start, stop):
    first = start // 256
    blocks = (stop - 1) // 256 + 1 - first
    _add(hist, 48 * start, 48 * (stop - start))
    _add(hist, 12288 + 32 * first, 32 * blocks)
    _add(hist, 15808 + 128 * first, 128 * blocks)


def _sparse(period):
    response = [0] * period
    for s in range(2560):
        row = [0] * period
        _source(row, 6 * s, 6 * s + 6)
        response = list(map(max, response, row))
    packets = [0] * period
    for b in range(1024):
        row = [0] * period
        _source(row, 15360 + 11 * b // 8, 15360 + (11 * b + 10) // 8 + 1)
        _source(row, 16768 + 11 * b, 16768 + 11 * (b + 1))
        packets = list(map(max, packets, row))
    tail = [0] * period
    _source(tail, 28032, (57546368 + 2047) // 2048)
    _add(tail, 29888, 3908608 // 128 - 29888)
    return Counter(sum(x) for x in zip(response, packets, tail, strict=True))


def _missing():
    assert 41 * 2 * 64 < 112347 and 7 * 31 * 4 < 1911
    assert _sparse(512) == {13: 16, 14: 168, 15: 184, 16: 112, 17: 32}
    assert _sparse(1024) == {8: 56, 9: 232, 10: 544, 11: 176, 12: 16}
    t = F(1912**2, 2 * 12 * 31 * 16**2)
    assert sum(t**i / factorial(i) for i in range(48)) > 800 * 2**18
    for b, d in [(10, 0), (11, 7), (12, 11), (13, 16), (14, 20)]:
        assert _DENSITY ** (4 * b) * 16**d * 2**3071 < 16 ** (128 * (4 * b - 34))
    print(
        "one native slot, position bound 12, two-position bound 17, comparison mass below 2^-3071"
    )


def _odd(work):
    physical.build(physical.HERE.parent, work, Path(dense.__file__).with_suffix(".cpp"))
    u, request = dense.fixture()
    value = sum(16**j for j in range(8) if j != 2)
    sites = [j for j, v in enumerate(u) if v == (-8 * value) % Q]
    assert len(sites) == 10080
    for j in sites:
        u[j] = (-7 * value) % Q
    (work / "setup.bin").write_bytes(u.tobytes())
    run([work / "trace"], input=request, text=True, cwd=work, check=True)
    x = _read(work / "prefix.i8", "b")
    assert len(x) == 30 * 1024 * 128
    clean = set()
    peak = 0
    for j in range(1024):
        cells = [x[k : k + 128] for k in range(128 * j, len(x), 128 * 1024)]
        peak = max(peak, sum(sum(sorted(map(abs, row))[-31:]) for row in cells))
        if all(
            all(t == (-7 if r == 25 else 0) for t in row) for r, row in enumerate(cells)
        ):
            clean.add(j)
    assert peak == 292 and len(clean) == 601
    selected = {
        i
        for i in range(512)
        if all((171 * (i - 1)) % 512 + s in clean for s in (0, 512))
    }
    assert len(selected) == 240
    assert F(1415, 1000) ** 2 > 2 and ((2 + F(1415, 1000)) / 4) ** 31 < F(1, 100)
    assert comb(88, 31) < 2**98
    assert comb(48, 31) * comb(31, 25) > 2 ** (129 - 68)
    for z in [-7 * 19, 7 * 19]:
        assert ((z + 8) // 16 + 8) % 16 - 8 == -8
    z = (_mass(80, 1, 1) * _mass(80, 1, 2) ** 3) ** 120
    assert F(81, 80) ** (4 * 126 * 64 - 1125) > z * 2**162
    print(
        "odd fixture, 240 middle columns, conditional capped mean above 2^94 for each pair"
    )


def _shifts():
    for k in range(1, 128):
        n = k & -k
        assert n <= 64 and (128 // n) % 2 == 0
        for c in range(1, 16, 2):
            assert (pow(c, 128 // n) + 1) % 4 == 2
    volume = sum(comb(128, j) * 15**j for j in range(31))
    q = 30 * 1024 * 127 * 8 * 2**64 * _DENSITY * volume / 2**464
    assert q + F(1, 2**320) < F(1, 2**160)
    print(
        "all odd shift comparisons, distance at least 31 outside prior mass below 2^-160"
    )


if __name__ == "__main__":
    _missing()
    _shifts()
    with TemporaryDirectory() as folder:
        _odd(Path(folder))
