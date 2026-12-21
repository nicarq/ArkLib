import argparse
import json
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from math import ceil, isqrt
from pathlib import Path

Q = 2**32 - 99
PPB = 10**9
S = 512 * PPB
G = Fraction(5 * S - 3 * 509958579976, 5)
M = 2**16
TV = Fraction(9, 2 * Q**2)
DENSITY = Fraction(2**128, Q**4)
SINGLE = Fraction(2**28 * (Q**3 + 9), Q**4)


def energies():
    counts = {0: 1}
    for _ in range(4):
        next_counts = Counter()
        for total, multiplicity in counts.items():
            for d in range(-8, 8):
                next_counts[total + 56 * d**2] += multiplicity
        counts = next_counts
    assert sum(counts.values()) == M
    assert sum(e * n for e, n in counts.items()) == 4816 * M
    return counts


GRID = energies()


class Table:
    def __init__(self, file):
        levels, self.cells, bands = json.loads(file.read_bytes())
        encoded = json.dumps([levels, self.cells]).encode()
        assert sha256(encoded).hexdigest() == (
            "1b403d6fc1592cc5ae09974e4ec02e137c8ceafaa568f48a6db9476aaca4c73c"
        )
        assert bands == [
            int(j >= 80) + int(j >= 240) + int(j >= 272) for j in range(512)
        ]
        assert levels[0] == 0 and levels[-1] == S and levels == sorted(levels)
        self.prices = [levels[0]]
        for value in levels[1:]:
            self.prices.extend([value] * 50)
        self.upper = []
        value = slope = 0
        for target in levels[1:]:
            slope = max(slope, target - value)
            self.upper.extend(50 * value + j * slope for j in range(50))
            value += slope
        self.upper.extend(
            50 * value + j * slope for j in range(12 * 14336 + 50 - len(self.upper))
        )
        self.upper = self.upper[49:]
        assert all(x >= 50 * self.price(i) for i, x in enumerate(self.upper))
        assert all(
            c - b >= b - a >= 0
            for a, b, c in zip(self.upper, self.upper[1:], self.upper[2:])
        )

    def price(self, energy):
        return self.prices[energy] if energy < len(self.prices) else S


def scalar(table, bases, total):
    threshold = 30 * total - 50 * sum(map(table.price, bases[240:]))
    costs = [
        max(0, sum(table.upper[e + 224 * k**2] for e in bases[:240]) - threshold)
        for k in range(9)
    ]
    weighted = costs[8] + 2 * sum(costs[1:8]) - 15 * costs[0]
    return (costs[0] + SINGLE * weighted) / 50


def statistics(tables):
    mean = variance = 0
    for col in tables:
        first = sum(x * n for x, n in col.items())
        mean += first
        variance += M * sum(x * x * n for x, n in col.items()) - first**2
    return Fraction(mean, M), 1 + isqrt(variance) // M


def loss(tables, target, bins):
    low = sum(map(min, tables))
    if target <= low:
        return statistics(tables)[0] - target
    if target >= sum(map(max, tables)):
        return Fraction(0)
    gap = target - low
    width = ceil(gap / bins)
    limit = ceil(gap / width)
    mass = {0: 1}
    overflow = moment = 0
    for col in tables:
        atoms = Counter()
        origin = min(col)
        for x, n in col.items():
            i, rem = divmod(x - origin, width)
            atoms[i] += n * (width - rem)
            if rem:
                atoms[i + 1] += n * rem
        step = sum(i * n for i, n in atoms.items())
        assert sum(atoms.values()) == width * M
        assert step == sum((x - origin) * n for x, n in col.items())
        moment = moment * width * M + overflow * step
        overflow *= width * M
        remaining = Counter()
        for i, n in mass.items():
            for j, m in atoms.items():
                if i + j >= limit:
                    overflow += n * m
                    moment += (i + j) * n * m
                else:
                    remaining[i + j] += n * m
        mass = remaining
    denominator = (width * M) ** len(tables)
    assert sum(mass.values()) + overflow == denominator
    return (moment * width - gap * overflow) / denominator


def block_tables(table, bases):
    result = []
    for e in bases:
        col = Counter()
        for x, n in GRID.items():
            col[table.upper[e + x]] += n
        result.append(col)
    return result


def charge(tables, target, bins):
    maximum = sum(map(max, tables))
    return DENSITY * loss(tables, target, bins) + TV * max(0, maximum - target)


def joint(table, bases, total):
    blocks = [block_tables(table, bases[i : i + 8]) for i in range(0, 240, 8)]
    moments = list(map(statistics, blocks))
    budget = 30 * total - 50 * sum(map(table.price, bases[240:]))
    offset = (budget - sum(mu for mu, _ in moments)) / sum(w for _, w in moments)
    targets = [mu + w * offset for mu, w in moments]
    assert sum(targets) == budget
    return sum(charge(b, z, 128) for b, z in zip(blocks, targets, strict=True)) / 50


def fixed_count(data):
    assert len(data) == 30 * 1024 * 128
    count = 0
    for start in range(0, len(data), 131072):
        block = data[start : start + 131072]
        for i in range(128):
            if block[i::128] != block[i : i + 1] * 1024:
                continue
            for k in (16, 32, 48):
                a = memoryview(block[(i - k) % 128 :: 128]).cast("b")
                b = memoryview(block[(i + k) % 128 :: 128]).cast("b")
                sign = -1 if i < k or i + k >= 128 else 1
                if any(x + sign * y != a[0] + sign * b[0] for x, y in zip(a, b)):
                    break
            else:
                assert block[i] == 0
                count += 1
    return count


def repack(data):
    assert len(data) == 240 * 128
    digits = memoryview(data).cast("b")
    assert min(digits) >= -8 and max(digits) <= 7
    out = bytearray(len(data))
    for i, d in enumerate(digits):
        j, pos = divmod(i, 128)
        half, r = divmod(pos, 64)
        slot, lane = divmod(r, 4)
        off = 128 * j + slot
        if lane == 0:
            out[off + 64 * half] = d % 256
        else:
            index = 4 - lane if half else lane
            u, v = off + 16 * index, off + 128 - 16 * index
            out[u] = (out[u] + d) % 256
            out[v] = (out[v] + (d if half else -d)) % 256
    return out


def preprice(raw, table):
    assert len(raw) == 6144 * 128
    data = memoryview(raw).cast("b")
    bases = [0] * 512
    image = [[] for _ in bases]
    for k in range(6144):
        j = k % 512
        e = sum(x**2 for x in data[128 * k : 128 * (k + 1)])
        assert e <= 14336
        if k < 3072:
            bases[j] += e
        elif 3312 <= k < 5712:
            image[j].append(e)
            bases[j] += e
        elif k >= 5712:
            assert j >= 80
            cap = 224 if j < 272 else 0
            assert e <= cap
            bases[j] += cap
    total = 0
    for j, group in enumerate(image):
        band = sum(j >= cutoff for cutoff in (80, 240, 272))
        p = table.cells[band]
        assert len(group) == 5 - int(band == 1)
        pooled = len(group) * p[sum(group) // len(group)]
        total += min(pooled, sum(map(p.__getitem__, group)))
    return bases, total


def masks(table, folder):
    for case in (6, 17, 56):
        prefix = folder / f"scatter{case}"
        yield f"{case} fixed {fixed_count(prefix.with_suffix('.s2').read_bytes())}"
        for i in range(4):
            raw = (folder / f"scatter{case}-{i}.bin").read_bytes()
            if not i:
                assert raw[3072 * 128 : 3312 * 128] == repack(
                    prefix.with_suffix(".digits").read_bytes()
                )
                images = raw[3312 * 128 : 5712 * 128]
            assert raw[3312 * 128 : 5712 * 128] == images
            bases, v = preprice(raw, table)
            assert 60 * v <= 100 * S - G
            old = scalar(table, bases, v)
            new = joint(table, bases, v)
            assert 0 < new <= Fraction(v, PPB)
            assert new <= Fraction(37 * v, 25000) < old <= S - Fraction(3 * v, 5)
            yield (
                f"mask {case} {i} V {v} scalar {ceil(PPB * old / v)} "
                f"joint {ceil(PPB * new / v)} residual 0"
            )


def thresholds(table, schedule, report):
    rows = [s.split("\t") for s in schedule.read_text().splitlines()]
    sizes = [r[5] for r in rows if r[:2] == ["fp32_dense", "final=30:1;precommitted="]]
    assert sizes == ["73231"]
    floor = 7726610880
    exception = Fraction(204, 199) * (S - Fraction(15037 * floor, 25000)) / G
    yield f"schedule {sizes[0]} exception ppb {ceil(exception)}"
    yield f"density excess in trillionths {ceil(10**12 * (DENSITY - 1))}"
    totals = [floor] + [
        i * PPB for i in (50, 100, 200, 300, 400, 450, 480, 500, 510, 600, 700, 800)
    ]
    for v, line in zip(totals, report[2:], strict=True):
        old, h = map(int, line.split()[3:6:2])
        assert 0 <= old < h < 90000
        credit = Fraction(37 * v, 25000)
        assert (
            scalar(table, [old] * 512, v) <= credit < scalar(table, [old + 1] * 512, v)
        )
        target = Fraction(30 * v - 50 * 272 * table.price(h), 30)
        value = 30 * charge(block_tables(table, [h] * 8), target, 192) / 50
        next_target = Fraction(30 * v - 50 * 272 * table.price(h + 1), 30)
        next_value = (
            30 * charge(block_tables(table, [h + 1] * 8), next_target, 192) / 50
        )
        assert value <= credit < next_value
        yield (
            f"V {v} one {old} four {h} gain {h - old} "
            f"charge {ceil(PPB * value / v)} bins 192"
        )


def compare(generated, lines):
    for actual, expected in zip(generated, lines, strict=True):
        if actual != expected:
            raise ValueError((actual, expected))
        print(actual, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    parser = argparse.ArgumentParser()
    for name in ("prices", "schedule", "captures", "quotes", "thresholds"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    table = Table(args.prices)
    lines = args.thresholds.read_text().splitlines()
    compare(thresholds(table, args.schedule, lines), lines)
    compare(masks(table, args.captures), args.quotes.read_text().splitlines())
