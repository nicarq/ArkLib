"""Replay the physical traces with the native fp32 decoder."""

import argparse
import math
import os
import random
import runpy
import subprocess
import tempfile
from array import array
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from functools import cache
from hashlib import sha256
from pathlib import Path

assert __debug__
HERE = Path(__file__).resolve().parent
SEED = 452
D = 2048
INDICES = (2, 3, 10)
TARGET = (6, 9, 30)
SIX = (310, 335, 2352, 2368, 2480, 2496)


@cache
def choose_table(n, k):
    return tuple(math.comb(i, k) for i in range(n))


def unrank(n, k, r):
    assert 0 <= r < math.comb(n, k)
    support = []
    while k:
        c = choose_table(n, k)
        j = bisect_right(c, r) - 1
        support.append(j)
        r -= c[j]
        k -= 1
    assert r == 0
    return support[::-1]


def root_mask(word):
    m = [0] * 64
    rank, signs = divmod(word, 1 << 41)
    b, a = divmod(rank, math.comb(64, 31))
    first = unrank(64, 31, a)
    left = [j for j in range(64) if j not in first]
    second = [left[i] for i in unrank(33, 10, b)]
    for i, j in enumerate(first + second):
        m[j] = (1 if i < 31 else 2) * (1 - 2 * ((signs >> i) & 1))
    return m


def word_from_support(support, signs):
    rank = sum(math.comb(t, i + 1) for i, t in enumerate(sorted(support)))
    assert rank < 2**98
    return (rank << 31) + signs


def later(word):
    m = [0] * 128
    rank, signs = divmod(word, 1 << 31)
    for j, t in enumerate(unrank(128, 31, rank)):
        m[t] = 1 - 2 * ((signs >> j) & 1)

    return m


def plant(rng, root, indices):
    return _plant_at(rng, root, indices, (0, 1280))


def _plant_at(rng, root, indices, offsets):
    required = {t for i in indices for t in range(8 * i, 8 * i + 8)}
    starts = sorted(t for t in required if t - 1 not in required)
    common = sorted(required.difference(starts))
    left = sorted(set(range(126)).difference(common))
    counts = [
        math.comb(len(common), j) * math.comb(len(left), 31 - j) ** 2
        for j in range(len(common) + 1)
    ]
    f = [
        sum(v for t, v in enumerate(root) if (k - 2 * t) % 8 < 4) % 2 for k in range(8)
    ]
    assert all(f[i] != f[i + 4] for i in range(4))
    parity = [[int(f[(b - t) % 8]) for t in range(126)] for b in range(4)]
    parity += [[int(starts[0] < t <= s) for t in range(126)] for s in starts[1:]]

    def labels(a):
        return tuple(sum(bits[t] for t in a) % 2 for bits in parity)

    while True:
        r = rng.randrange(sum(counts))
        for j, n in enumerate(counts):
            if r < n:
                break
            r -= n
        shared = rng.sample(common, j)
        a, b = [shared + rng.sample(left, 31 - j) for _ in range(2)]
        if labels(a) == labels(b):
            break
    while True:
        wa, wb = [word_from_support(s, rng.getrandbits(31)) for s in [a, b]]
        mm = [x + y for x, y in zip(later(wa), later(wb), strict=True)]
        h = 2 * sum(mm[: starts[0] + 1]) - sum(mm)
        if h % 4 == 2:
            break
    available = [
        t
        for t in range(126)
        if all(
            ((16 * t + h + j) % D) // 128 not in indices
            for h in offsets
            for j in range(256)
        )
    ]
    assert len(common) == 22 and len(available) == (72 if len(offsets) == 1 else 42)
    wc = word_from_support(rng.sample(available, 31), rng.getrandbits(31))
    return [wa, wb, wc]


def recipe(block, slots, selected):
    rows = sorted({6 * s // 256 for s in slots} | {109, (16768 + 11 * block) // 256})
    rng = random.Random(SEED)
    root = root_mask(rng.getrandbits(128))
    one = [rng.getrandbits(129) for _ in rows]
    two = [rng.getrandbits(129) for _ in range(30)]
    forced = (
        _plant_at(rng, root, INDICES, (0,))
        if block == 315
        else plant(rng, root, INDICES)
    )
    for r, w in zip([55, 58, 109], forced, strict=True):
        one[rows.index(r)] = w
    if selected is not None:
        rng = random.Random(SEED + 4125)
        for _ in range(selected * 30):
            rng.getrandbits(129)
        two = [rng.getrandbits(129) for _ in range(30)]
    header = [block, len(slots), len(rows), *slots, *rows]
    return " ".join(map(str, header + root + [v for w in one + two for v in later(w)]))


def build(base, work, driver="physical.cpp"):
    prefix, sep, _ = (base / "native/source.cpp").read_text().partition("int main(")
    assert sep and "L lv[]" in prefix
    (work / "combined.cpp").write_text(prefix + (HERE / driver).read_text())
    subprocess.run(
        [
            os.environ.get("CXX", "c++"),
            "-std=c++17",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-I",
            HERE,
            "combined.cpp",
            "-o",
            "trace",
        ],
        cwd=work,
        check=True,
    )


def sample(work, n):
    rng = random.Random(SEED + 777)
    with (work / "sample.bin").open("wb") as out:
        for _ in range(n):
            array(
                "h", [v for _ in range(12) for v in later(rng.getrandbits(129))]
            ).tofile(out)


CHECKS = {
    315: (
        (
            "0b1a747d689a27eb620c1c0edb98b02513ca7665fa1f6f1b1ac59d79295e4a55",
            "205eeecee05b321784179ecfde0b8c2b8dea4e1655a4830d718d347b7f9aa153",
            "d5d16d2be5d966f764d6378a9e0d4ce104887cdb6fca5be10af36077c4e6ded3",
        ),
        [67390, 65786, 65097],
        [9480, 7694, 9185],
        25130889895,
        25181643896,
        17811,
        1051618,
        192,
    ),
    1016: (
        (
            "fc26c8cf093bee0788d60cb9981e7b7693650172026f2cb61427357c4dd5f5d0",
            "f4d466111d07bb3aa36bb0de433eabd29800af35db87011e56baae02ab57320c",
            "afa6f8991eaa28e0b5a0c21679dd1b7789d10e8070398e25211b7911038fd15c",
        ),
        [61392, 63775, 64920],
        [7270, 6635, 8225],
        14902035742,
        14905793849,
        20900,
        1029979,
        95,
    ),
    1022: (
        (
            "eccd8fb69a16dce2cdfcfa9d5d75064f0961de3c2448e78c2f391208ce2295cb",
            "d783409bcc5b415d18a48172a2c305000ce4311cac9151b15820dd027511d30d",
            "262aab95802957b009539c1ec313a49b3ebe10763510a96d9de2f2b94fbfd3e7",
        ),
        [60683, 62352, 66907],
        [7872, 8212, 8309],
        19870853024,
        19908969340,
        19199,
        1040378,
        144,
    ),
}


def check_trace(base, work, block):
    hashes, expected, middle, physical, allowance, bits, weight, _ = CHECKS[block]
    for name, digest in zip(["active.i8", "x2.i8", "x3.i8"], hashes, strict=True):
        assert sha256((work / name).read_bytes()).hexdigest() == digest
    if block == 315:
        x = memoryview((work / "x2.i8").read_bytes()).cast("b")
        for row, col in ((0, 98), (1, 514), (3, 194)):
            start = row * 1024 * 128
            assert not any(x[start : start + 128])
            start += col * 128
            assert all(x[start : start + 128])
        for i in INDICES:
            for c in (7, 71, 199, 39, 103, 231):
                cell = 48 * c + 5 + i
                assert cell % 1024 == 341 + i + 512 * (c % 64 == 39)
                values = x[128 * cell : 128 * (cell + 1)]
                assert Counter(map(abs, values)) == {0: 48, 4: 32, 8: 48}
    data = (work / "x3.i8").read_bytes()
    assert len(data) == 5904 * 128
    print("X3", hashes[2])
    w = memoryview(data).cast("b")
    assert max(map(abs, w)) <= 16 and max(map(abs, w[5712 * 128 :])) <= 2
    cells = [sum(x * x for x in w[i : i + 128]) for i in range(0, len(w), 128)]
    assert max(cells[5712:]) <= 224
    actual = [sum(cells[j::512]) for j in range(512)]
    column = [sum(cells[j:5712:512]) + 224 * (80 <= j < 272) for j in range(512)]
    assert all(a <= b for a, b in zip(actual, column, strict=True))
    large = []
    charge = 0
    den = 512 * 10**9
    for j, v in enumerate(column):
        ix = 3312 + 8 * (160 + (j // 8 + 2) % 64)
        empty = not any(cells[ix : ix + 8])
        cutoff = ([59900, 58100] if j < 80 else [54800, 53150])[empty]
        if v > cutoff:
            large.append(j)
        charge += (
            den
            if v > 72000
            else 10266216726
            if v > cutoff
            else (778520110 + 1016171107 * (j < 80))
        )
    assert (
        tuple(large) == TARGET
        and max(column) == max(expected)
        and charge == 505310561407
    )
    assert [column[j] for j in large] == expected
    for j, m in zip(large, middle, strict=True):
        response = cells[j:3072:512]
        assert response[::3] == [14336, 14336] and sum(response[2::3]) == m
        high = sum(response[1::3])
        opening = cells[j + 3072]
        images = cells[j + 7 * 512 : 5712 : 512]
        assert len(images) == 5 and all(images)
        assert 28672 + m + high + opening + sum(images) == column[j]
        print(
            "j",
            j,
            "V",
            column[j],
            "low, middle, high, opening, images",
            28672,
            m,
            high,
            opening,
            images,
        )
    print(
        "TwoTail first", max(column) > 72000, "third", len(large) >= 3, "total", charge
    )
    tables = []
    for n in (11, 12):
        lines = (base / "l3" / f"direct{n}.txt").read_text().splitlines()
        assert all(int(line.split()[0]) == 50 * j for j, line in enumerate(lines))
        table = [int(line.split()[1]) for line in lines]
        assert sorted(table) == table and table[-1] == den
        tables.append(table)

    def direct(xs):
        return sum(tables[int(j < 80)][(v + 49) // 50] for j, v in enumerate(xs))

    assert direct(actual) == physical and direct(column) == allowance
    q = Fraction(physical, den)
    assert q**4096 * (2**bits) < 1
    assert 1 / (1 - q) < Fraction(weight, 10**6)
    assert 1 - q > Fraction(1, 40)
    coarse = Fraction(charge, den)
    assert 2**77 * coarse**4096 < 1 < 2**78 * coarse**4096
    assert Fraction(47738, 10**5) < 1 - 40 * (1 - coarse) < Fraction(47739, 10**5)
    print(
        "direct numerator",
        physical,
        "allowance numerator",
        allowance,
        "denominator",
        den,
    )
    print("retry < 2^-" + str(bits), "W <", weight / 10**6, "hinge 0 overhang 0")


def run(base, work, n):
    layout = runpy.run_path(str(base / "universal/thirdlayout.py"))
    additions = {145, 161, 641, 817, 993, 2347, 2358, 2385, 2475, 2486}
    strengthened = sorted((layout["slots"] - {310}) | additions)
    build(base, work)
    if n:
        sample(work, n)
    for block, slots, selected in [
        (1016, SIX, 1490),
        (layout["block"], sorted(layout["slots"]), None),
        (315, strengthened, None),
    ]:
        print("block", block, "slots", slots, flush=True)
        sub = subprocess.run(
            [work / "trace"],
            check=False,
            cwd=work,
            input=recipe(block, slots, selected),
            text=True,
            capture_output=True,
        )
        print(sub.stdout + sub.stderr, end="", flush=True)
        sub.check_returncode()
        if block in (1022, 315):
            pivots = next(
                line for line in sub.stdout.splitlines() if line.startswith("pivots ")
            )
            expected = layout["addresses"]
            if block == 315:
                expected = {v + 2 if v % 64 == 40 else v for v in expected}
            assert list(map(int, pivots.split()[1:])) == sorted(expected)
        if n == 8192:
            assert (
                f"sample 8192 rejected {CHECKS[block][-1]}" in sub.stdout.splitlines()
            )
        check_trace(base, work, block)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--base", type=Path, default=HERE.parent)
    p.add_argument("--samples", type=int, default=0)
    args = p.parse_args()
    assert args.samples >= 0
    with tempfile.TemporaryDirectory() as tmp:
        run(args.base.resolve(), Path(tmp), args.samples)
