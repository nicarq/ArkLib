import random
import subprocess
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import comb, factorial
from pathlib import Path
from tempfile import TemporaryDirectory

import affine_profile as profile
import physical
import residual_price as residual
import shift_budget as direct
from joint_response import _unpack
from shared import _digest, _read

assert __debug__
_SCALE = 1 << 40
_WEIGHTS = [1, 2, 2, 2] * 32
_PREFIX = "836d23d37e0e15817e7f5b1ee6bde823230f09f0f9a8ef28fe59b7e1b43a466f"
_THIRD = "9ff51d9754897b9461f6b10d82bc544329dab4ca31d5b865f0ac69ef92eee323"


def _trace(work):
    rng = random.Random(2753)
    masks = []
    for count, bits, decode in (
        (1024, 128, physical.root_mask),
        (140, 129, physical.later),
    ):
        for _ in range(count):
            masks.extend(decode(rng.getrandbits(bits)))
    physical.build(physical.HERE.parent, work, Path(__file__).with_suffix(".cpp"))
    subprocess.run(
        [work / "trace"],
        cwd=work,
        input=" ".join(map(str, masks)),
        text=True,
        check=True,
    )
    assert (
        _digest(work / "prefix.i8") == _PREFIX and _digest(work / "third.i8") == _THIRD
    )


def _ceil(n, d):
    return (n + d - 1) // d


def _mask_remainder():
    ranks = 1 << 98
    v = physical.unrank(128, 31, ranks)
    assert v[-3:] == [121, 122, 126]
    total = 0
    for n, k in ((126, 31), (122, 30), (121, 29)):
        total += comb(n, k)
        assert F(k, n) >= F(29, 121)
        assert 1 - F(2 * k * (n - k), n * (n - 1)) < F(64, 100)
    assert 0 < ranks - total < ranks // 800
    return _ceil(_SCALE * (ranks - total), ranks)


@cache
def _penalty(h):
    values = []
    for x in range(17):
        j = (h * x + 64) % 128 - 64
        values.append((65536 * j * j) // (3321 + j * j))
    return sorted(enumerate(values), key=lambda t: -t[1])


def _factor(hist, h, extra):
    drop = 7
    loss = 0
    for i, cost in _penalty(h):
        n = hist[i]
        if drop:
            use = min(n, drop)
            n -= use
            drop -= use
        loss += n * cost
    b = 29 * loss
    d = 121 * 65536
    den = 6 * d**3 + 6 * b * d * d + 3 * b * b * d + b**3
    return min(_SCALE, extra + _ceil(_SCALE * 6 * d**3, den))


def _frequency(rows, h, extra, limit):
    upper = _SCALE
    for row in rows:
        upper = _ceil(upper * _factor(row, h, extra), _SCALE)
        if upper * limit.denominator <= limit.numerator * _SCALE:
            return True
    return False


def _response_bound(x2):
    assert len(x2) == 30 * 1024 * 128 and min(x2) >= -16 and max(x2) <= 16
    extra = _mask_remainder()
    first = F(52, 10000)
    other = F(1, 10**8)
    worst = 0
    mixed = 30
    for col in range(1024):
        rows = []
        variance = 0
        for r in range(30):
            i = (1024 * r + col) * 128
            vals = sorted(map(abs, x2[i : i + 128]))
            freq = Counter(vals)
            rows.append(tuple(freq[j] for j in range(17)))
            variance += sum(x * x for x in vals[-31:])
        worst = max(variance, worst)
        mixed = min(mixed, sum(8 <= sum(f[1::2]) <= 120 for f in rows))
        for h in range(1, 65):
            assert _frequency(rows, h, extra, first if h == 1 else other)
    assert F(31415, 10000) ** 2 * 3321 > 32768
    assert mixed >= 27 and worst <= 84126
    parity = F(65, 100) ** mixed
    lower = 448 * (43 - F(43, 2) * (4 * first + (252 + 16) * other + 2 * parity))
    assert lower > 19040
    power = F(1912**2, 2 * worst)
    assert power > 21
    e = sum(F(1, factorial(i)) for i in range(8))
    tail = sum((power - 21) ** i / factorial(i) for i in range(7))
    assert e**21 * tail > 2**18 * 10000
    print(
        "variance cap",
        worst,
        "mixed rows",
        mixed,
        "mean lower",
        int(lower),
        "pass loss below 1/10000",
        flush=True,
    )


@cache
def _intercept(n, small, slope):
    bins = profile._scores(n, 0, 1, False)
    prices = direct._prices(small)
    line = min(
        prices[min(i, len(prices) - 1)] - 50 * i * slope
        for i in range(1600 + len(bins))
    )
    return tuple(
        line + max(50 * slope * i - t * 125000 * v for i, v in enumerate(bins))
        for t in profile._RATES
    )


def _support(known2):
    assert len(known2) == 512 and max(known2) + 2 * 57344 <= 2 * 80000
    line = [2 * residual._PRIMARY * 125000 * t for t in profile._RATES]
    total = 0
    for j, h in enumerate(known2):
        n, sm = 5 - (80 <= j < 240), j >= 80
        q = (h + 2 * 19264 + 50) // 100
        change = residual._entry(n, sm, q, 96) - residual._entry(n, sm, q - 1, 96)
        slope = 1000 * max(1, (change + 25000) // 50000)
        total += slope
        line = [
            x + 2 * y + slope * h
            for x, y in zip(line, _intercept(n, sm, slope), strict=True)
        ]
    constant = F(min(line), 2)
    top = constant + 57344 * total
    expected = constant + 19040 * total
    assert top >= direct.BAND and expected > direct.BAND
    bound = (expected - residual._THRESHOLD) / (top - residual._THRESHOLD) - F(1, 10000)
    assert bound > F(1, 256)
    print(
        "support constant",
        constant,
        "slope sum",
        total,
        "minorant mean above",
        expected,
        "price before coverage above 1/256",
    )


def _coverage_envelope(base, s, skipped):
    tables = [direct._prices(j >= 80) for j in range(512)]
    offsets = [_ceil(y, 50) for y in base]
    assert len(offsets) == len(tables)
    assert max(offsets) + s < min(map(len, tables))
    worst = 0
    for x in range(s // 2, s + 1):
        y = min(x, s - x)
        total = 0
        gaps = []
        for v, b in zip(tables, offsets, strict=True):
            total += v[b + y]
            gaps.append(v[b + x] - v[b + y])
        worst = max(worst, total + sum(sorted(gaps)[-skipped:]))
    return worst


def _pair_check(known, base, energy):
    r = Counter(
        (5 - (80 <= j < 240), j >= 80, _ceil(h + 38000, 100))
        for j, h in enumerate(known)
    )
    flat, _ = profile._bound(0, 1, False, 1, r)
    assert flat == 513595750399 > direct.BAND
    edge = _coverage_envelope(base, 1167, 11)
    wider = _coverage_envelope(base, 1167, 12)
    assert edge <= residual._THRESHOLD < wider
    first = sum(direct._prices(j >= 80)[_ceil(b, 50) + 584] for j, b in enumerate(base))
    last = sum(direct._prices(j >= 80)[_ceil(b, 50) + 587] for j, b in enumerate(base))
    assert first > residual._THRESHOLD and last >= direct.BAND
    response = [sum(energy[j:3072:512]) for j in range(512)]
    high = [
        sum(energy[i] for i in range(j, 3072, 512) if i % 3 == 2) for j in range(512)
    ]
    assert max(response) == 22058 and max(high) == 290
    print("flat A at 19000", flat, "envelopes", edge, wider, "flat prices", first, last)


def _tilt_bits(n, high):
    def moment(w):
        return sum(81 ** (w * x * x) * 80 ** (w * (64 - x * x)) for x in range(-8, 8))

    cost = (58300 - 2 * high) * n // 256
    num = (16 ** (4 * n)) * 81**cost * 80 ** (448 * n - cost)
    den = (moment(1) * moment(2) ** 3) ** n
    bits = (num // den).bit_length() - 1
    assert den << bits < num < den << (bits + 1)
    return bits


def _pair_grid():
    assert 8 * 128 * 4 - 30 * 129 == 226
    a = direct._counts(128, 384)
    b = direct._counts(256, 768)
    assert sum(a[29350:]) * 2**112 > sum(a)
    assert sum(b[55997:]) * 2**165 < sum(b) < sum(b[55997:]) * 2**166
    bits = [[_tilt_bits(n, h) for h in (300, 600, 1024)] for n in (256, 240, 224, 192)]
    assert bits == [[190, 180, 164], [178, 168, 154], [167, 157, 144], [143, 135, 123]]
    assert F(512**2 * 2**12, 2**168) == F(1, 2**138)
    print("unprojected grid loss at least 226 bits, tilt bits", bits)


def _profile(x3):
    assert len(x3) == 5904 * 128
    energies = []
    excess2 = []
    for i in range(0, 5712 * 128, 128):
        cell = x3[i : i + 128]
        digits = _unpack(cell)
        energies.append(sum(x * x for x in cell))
        excess2.append(
            sum(w * residual._excess(x) for w, x in zip(_WEIGHTS, digits, strict=True))
        )
    known = []
    base = []
    histogram = Counter()
    price = 0
    for j in range(512):
        bits = 224 * (80 <= j < 272)
        base.append(bits + sum(energies[3072 + j :: 512]))
        fixed = bits + sum(energies[3072 + j : 3312 : 512])
        fixed2 = 2 * fixed + sum(excess2[3312 + (j - 3312) % 512 : 5712 : 512])
        known.append(fixed2)
        h2 = fixed2 + 2 * sum(energies[j:3072:512])
        histogram[5 - (80 <= j < 240), j >= 80, _ceil(h2, 100)] += 1
        table = direct._prices(j >= 80)
        price += table[min(_ceil(bits + sum(energies[j::512]), 50), len(table) - 1)]
    a, _ = profile._bound(0, 1, False, 1, histogram)
    print("recorded A", a, "direct with bit caps", price, flush=True)
    assert a >= direct.BAND and price < residual._THRESHOLD
    _support(known)
    _pair_check(known, base, energies)
    _pair_grid()


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        _trace(folder)
        _profile(_read(folder / "third.i8", "b"))
        _response_bound(_read(folder / "prefix.i8", "b"))
