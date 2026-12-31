from fractions import Fraction
from math import comb, isqrt, prod
from pathlib import Path
from struct import pack, unpack
from subprocess import run
from tempfile import TemporaryDirectory

assert __debug__
_ROWS = (
    "12132212322233112423424424220222024022024420024302440222240022022232113133212321242224044222402020220424220224210203202202442440",
    "33323112112223222002220242204002424220044024443202200414442424242212323321111233200222122202020220244222224222100224442020422224",
    "23111122223122212002222402244020022224212424224222442420202004233333323111232122002242024242220124000201024240244220440224022242",
    "12232212333232212400240042222200422241422203022022422004004000242331312321231332442442222222224220442124442320424222022224440422",
    "11121222132231322224222240424402242243202104200202422224222202203112231223223331202044424404200202042102432242200442404422202224",
)


def _cells():
    cells = [[int(a) - 2 for a in s] for s in _ROWS]
    for row in cells:
        assert len(row) == 128 and sum(49 * a * a for a in row) == 10143
        assert all(abs(row[i]) <= 1 for i in (*range(16), *range(64, 80)))
        for i in range(16, 64):
            a, b = row[i], row[64 + 16 * (4 - i // 16) + i % 16]
            assert a + b in (-2, 0, 2) and a - b in (-2, 0, 2)
    return [[[row[i - t] * (1 if t <= i else -1) for t in range(128)]
             for row in cells] for i in range(128)]


def _slots():
    slots = [0] * 128
    rank = 2**98
    for d in range(31, 0, -1):
        j = max(j for j in range(128) if comb(j, d) <= rank)
        rank -= comb(j, d)
        slots[j] = d
    assert rank == 0 and sorted(slots)[-31:] == list(range(1, 32))
    return slots


def _roots():
    unit = 2**100
    c = 0
    for _ in range(5):
        c = isqrt(unit * (unit + c) // 2)
    values = [unit, c]
    for _ in range(126):
        values.append(2 * c * values[-1] // unit - values[-2])
    values[32] = values[96] = 0
    weights = [sum(values[k * v % 128] for v in range(38, 91)) for k in range(128)]
    return pack("256d", *(v / unit for v in values), *(v / (128 * unit) for v in weights))


def _joint(taps, slots):
    data = pack("40960i", *(a for site in taps[:64] for row in site for a in row))
    data += pack("128i", *slots) + _roots()
    with TemporaryDirectory() as folder:
        binary = Path(folder) / "joint"
        run(["clang++", "-std=c++20", "-Wall", "-Wextra", "-Werror", "-O3",
             "-ffp-contract=off", Path(__file__).with_suffix(".cpp"), "-o", binary], check=True)
        output = run([binary], input=data, stdout=-1, check=True).stdout
    entries = list(map(Fraction, unpack("4096d", output)))
    error = Fraction(1, 10**7)
    bounds = []
    for i in range(64):
        p = entries[i * 65] - error
        assert p > Fraction(17, 1000)
        total = sum(entries[64 * min(i, j) + max(i, j)] + error for j in range(64))
        bounds.append(total / p**2)
    assert max(bounds) < 124
    print("maximum ratio in thousandths, rounded down", int(1000 * max(bounds)))


def _mask(row, slots):
    poly = [1] + [0] * 31
    prefix = 0
    for t, (a, d) in enumerate(zip(row, slots, strict=True)):
        left, right = 136 * (2 + a), 136 * (2 - a)
        if d:
            prefix = (prefix << left) + (prefix << right) + poly[d]
        for m in range(min(31, t + 1), 0, -1):
            poly[m] += (poly[m - 1] << left) + (poly[m - 1] << right)
    counts = [(prefix >> (136 * i)) % 2**136 for i in range(125)]
    assert sum(counts) == 2**129
    return sum(n << (648 * i) for i, n in enumerate(counts))


def _standalone(taps, slots):
    failures = 0
    for site in taps:
        law = prod(_mask(row, slots) for row in site)
        counts = [(law >> (648 * i)) % 2**648 for i in range(621)]
        assert sum(counts) == 2**645
        failures += sum(v for i, v in enumerate(counts) if not -528 <= 7 * (i - 310) <= 495)
    assert 512 * failures * 10**7 // 2**645 == 2855885
    print("standalone union price in ten-millionths, rounded down", 2855885)


if __name__ == "__main__":
    _taps, _slot = _cells(), _slots()
    _joint(_taps, _slot)
    _standalone(_taps, _slot)
