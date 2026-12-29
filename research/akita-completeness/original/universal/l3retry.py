import argparse
import csv
import hashlib
import io
import lzma
import math
import struct
from array import array
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from pathlib import Path

assert __debug__
HERE = Path(__file__).resolve().parent
N = 4096
UNIT = 10**9
DEN = 512 * UNIT
POWER = DEN**N
EARLY = Q(10**36, (10**12 - 3279282600) * (10**12 - 1500) * (10**12 - 4719806100))
assert EARLY < Q(125, 124)
WIDTH = 5904 * 128
PROFILE = 5904 * 2 + 512 * 17
VIRTUAL = tuple(224 if 80 <= j < 272 else 0 for j in range(512))
BASE = tuple(1794691217 if j < 80 else 778520110 for j in range(512))
assert sum(BASE) == 479895984880
SCALE = 10**12
SUMPROD = getattr(math, "sumprod", lambda x, y: sum(a * b for a, b in zip(x, y)))


def up(x, y):
    return -(-x // y)


def ceilroot(x):
    a = math.isqrt(x)
    return a + int(a * a < x)


def table(name):
    for path in (
        HERE / name,
        HERE.parent / "l3" / name,
        HERE.parent / "universal" / name,
    ):
        if path.exists():
            return [
                tuple(map(int, row.split())) for row in path.read_text().splitlines()
            ]
    raise FileNotFoundError(name)


def read_price(name):
    pairs = table(name)
    prices = tuple(x[1] for x in pairs)
    assert all(k == i * 50 for i, (k, v) in enumerate(pairs))
    assert prices[0] == 0 and prices[-1] == DEN and tuple(sorted(prices)) == prices
    return prices


DIRECT11 = read_price("direct11.txt")
DIRECT12 = read_price("direct12.txt")
SINGLE = read_price("single.txt")


def price(data, value):
    return data[min((value + 49) // 50, len(data) - 1)]


def cylinders():
    n, k, left = 128, 31, 1 << 98
    while left:
        j = max(i for i in range(k, n + 1) if math.comb(i, k) <= left)
        count = math.comb(j, k)
        yield j, k, count
        n, k, left = j, k - 1, left - count


def angular_majorant(radius):
    p = Q(123, 500)
    r = p / (1 - p)
    q = Q(957, 1000)
    H = (q**16 + q ** (-16)) / 2
    D = H / (1 + p * (H - 1))
    s = 2 * r / (1 + r * H) ** 2
    assert s > Q(328, 1000) and D < Q(1183, 1000)
    assert 1 + Q(44, 1000) + Q(44, 1000) ** 2 / 2 > 1 / q
    total = 0
    for n, k, mass in cylinders():
        if n < 100:
            total += mass * Q(1183, 1000) ** 31
        else:
            normal = mass * p**k * (1 - p) ** (n - k)
            u = min(Q(1), Q(radius + 128 - n, n))
            product = (1 - Q(328, 1000) * (1 - u)) ** (n // 2)
            total += mass * Q(1183, 1000) ** (31 - k) * product / normal
    return total / (1 << 98)


def circle_limit(j):
    return 51 if 48 <= j < 480 else 64


def check_angular():
    assert 51**2 + (Q(44, 1000) * 780) ** 2 <= 63**2
    assert 64**2 + (Q(44, 1000) * 780) ** 2 <= 74**2
    costs = {51: angular_majorant(63), 64: angular_majorant(74)}
    data = table("angular.txt")
    assert [j for j, w in data] == list(range(40, 513))
    for j, w in data:
        if j < 495:
            assert costs[circle_limit(j)] * 10**24 <= w
        else:
            assert w == 10**24
    return [up(cost * 10**12, 1) for cost in costs.values()]


@cache
def cos_bounds(k):
    k %= 1024
    if k > 512:
        return cos_bounds(1024 - k)
    if k > 256:
        a, b = cos_bounds(512 - k)
        return -b, -a
    if k == 256:
        return 0, 0
    if k == 0:
        return SCALE, SCALE
    a, b = cos_bounds(2 * k)
    return math.isqrt(SCALE * (SCALE + a) // 2), ceilroot(up(SCALE * (SCALE + b), 2))


def cos_grid(j):
    line = []
    for a in range(17):
        lo, hi = cos_bounds(j * a)
        c = (lo + 5 * 10**7) // 10**8
        assert max(abs(c * 10**8 - lo), abs(c * 10**8 - hi)) <= 10**8
        line.append(c)
    return tuple(line), 10000 * circle_limit(j) - 128


GRID = tuple(cos_grid(j) for j in range(40, 495))


@cache
def angular_ok(hist):
    assert sum(hist) == 128
    if sum(a * n for a, n in enumerate(hist)) > 780:
        return False
    if sum(a * a * n for a, n in enumerate(hist)) > 10941:
        return False
    return all(abs(SUMPROD(hist, coeff)) <= lim for coeff, lim in GRID)


def verify_pack(raw, logical=None):
    def signed(k):
        return k - 256 if k >= 128 else k

    for binary, l, h in ((False, 0, 5712 * 128), (True, 5712 * 128, WIDTH)):
        a = 1 if binary else 8
        valid = bytes(int(-a <= signed(v) < a) for v in range(256))
        chunk = raw[l:h]
        u = bytearray(len(chunk))
        for base in (0, 64):
            for k in range(16):
                j = base + k
                data = chunk[j::128]
                assert all(data.translate(valid))
                u[4 * k + base :: 128] = data
        for i in (1, 2, 3):
            for k in range(16):
                lhs = chunk[16 * i + k :: 128]
                rhs = chunk[64 + 16 * (4 - i) + k :: 128]
                xx = bytearray()
                yy = bytearray()
                for p, q in zip(lhs, rhs, strict=True):
                    x, y = signed(p) - signed(q), signed(p) + signed(q)
                    assert x % 2 == 0 and -2 * a <= x < 2 * a and -2 * a <= y < 2 * a
                    xx.append((x // 2) & 255)
                    yy.append((y // 2) & 255)
                u[4 * k + i :: 128] = xx
                u[64 + 4 * k + 4 - i :: 128] = yy
        if logical is not None:
            assert u == logical[l:h]


def make_profile(raw, logical=None):
    assert len(raw) == WIDTH
    verify_pack(raw, logical)
    signed = array("b", raw)
    energies = []
    histograms = bytearray()
    for i in range(5904):
        x = signed[128 * i : 128 * (i + 1)]
        energy = SUMPROD(x, x)
        assert energy <= (224 if i >= 5712 else 14336)
        energies.append(energy)
        if 4592 <= i < 5104:
            counts = Counter(map(abs, x))
            histograms.extend(counts[a] for a in range(17))
    return struct.pack("<5904H", *energies) + histograms


def masks(folder, n):
    path = folder / f"L3_n{n}_mask"
    if path.exists():
        v = struct.unpack("<756i", path.read_bytes())
        assert v[::63] == (31,) * 12
        rows = [
            list(zip(v[i + 1 : i + 63 : 2], v[i + 2 : i + 63 : 2], strict=True))
            for i in range(0, 756, 63)
        ]
    else:
        text = (folder / f"L3_n{n}_chal.txt").read_text()
        rows = [
            [tuple(map(int, r.split(":"))) for r in s.split(",")]
            for s in text.splitlines()
        ]
    assert len(rows) == 12
    for row in rows:
        assert len(row) == 31 and len({t for t, c in row}) == 31
        assert all(0 <= t < 128 and abs(c) == 1 for t, c in row)
        assert sum(math.comb(t, i + 1) for i, (t, c) in enumerate(sorted(row))) < 2**98
    return rows


def polynomials(raw):
    tmp = bytearray(2 * len(raw))
    tmp[::2] = raw.translate(bytes((i + 128) % 256 for i in range(256)))
    bias = int.from_bytes(b"\x80\x00" * 128, "little")
    return [
        int.from_bytes(tmp[i : i + 256], "little") - bias
        for i in range(0, len(tmp), 256)
    ]


def replay(folder, raw, forced):
    xs = polynomials(raw) + [0] * 240
    assert len(xs) == 6144
    out = []
    for n in range(len(list(folder.glob("L3_n*_z.i32")))):
        rows = masks(folder, n)
        m = [sum(c << (16 * t) for t, c in r) for r in rows]
        z = struct.unpack("<65536i", (folder / f"L3_n{n}_z.i32").read_bytes())
        assert min(z) >= -5952 and max(z) <= 5952
        for j in range(512):
            val = sum(c * x for c, x in zip(m, xs[j::512], strict=True))
            obs = int.from_bytes(
                b"".join(
                    (x + 32768).to_bytes(2, "little")
                    for x in z[128 * j : 128 * j + 128]
                ),
                "little",
            ) - int.from_bytes(b"\0\x80" * 128, "little")
            assert (obs - val) % ((1 << 2048) + 1) == 0, (folder, n, j)
        out.append((min(z), max(z)))
    assert out and len(out) <= N
    passed = [lo >= -528 and hi <= 495 for lo, hi in out]
    if forced:
        log = (folder / "log_prover.tsv").read_text()
        assert all(passed) and len(out) == 3
        for level, n in ((1, 0), (3, 0), (3, 1)):
            assert f"FORCEDREJECT\tlevel={level}\tnonce={n}" in log
    else:
        assert passed == [False] * (len(out) - 1) + [True]
    return " ".join(f"{lo}/{hi}" for lo, hi in out)


def source_label(path):
    if path.name == "source.bin":
        return "constructed"
    if path.name == "c755712.i8":
        return "packed-only"
    folder = path.parent
    log = folder / "log_prover.tsv"
    if log.exists() and "FORCEDREJECT" in log.read_text():
        return "forced-control"
    stdout = folder / "stdout"
    record = (stdout if stdout.exists() else folder / "stdout.log").read_text()
    if "simulation_complete=true" in record:
        return "paired-simulation"
    assert "verified=true" in record
    return "reported-verified"


def sources(base):
    patterns = (
        "ext/*/runs/*/L3_n0_input.i8",
        "ext/source-audit/cross/L3_n0_input.i8",
        "ext/*/runs/*/L3_src_committed.i8",
        "ext/gram-audit/source.bin",
        "ext/results/audit/source.bin",
        "s11/*/L3_src_committed.i8",
        "w6/*/dump/c755712.i8",
    )
    paths = {}
    for pattern in patterns:
        name, tail = pattern.split("/", 1)
        for path in base[name].glob(tail):
            paths[name + "/" + path.relative_to(base[name]).as_posix()] = path
    return sorted(paths.items())


def extract(base):
    records = []
    profiles = {}
    seen_logical = set()
    logical_digest = {}
    for name, path in sources(base):
        raw = path.read_bytes()
        key = hashlib.sha256(raw).hexdigest()
        label = source_label(path)
        logical = None
        if path.name == "L3_src_committed.i8":
            logical = (path.parent / "L3_src_logical.i8").read_bytes()
            assert logical == (path.parent / "L2_built_witness.i8").read_bytes()
        if key not in profiles or logical is not None and key not in seen_logical:
            profiles[key] = make_profile(raw, logical)
        if logical is not None:
            if key in seen_logical:
                assert hashlib.sha256(logical).digest() == logical_digest[key]
            else:
                logical_digest[key] = hashlib.sha256(logical).digest()
                seen_logical.add(key)
        bounds = (
            ""
            if label in ("packed-only", "constructed")
            else replay(path.parent, raw, label == "forced-control")
        )
        records.append((name, label, key, bounds))
    return records, profiles


def read_profiles(path):
    raw = lzma.decompress(path.read_bytes())
    assert len(raw) % (PROFILE + 32) == 0
    return {
        raw[i : i + 32].hex(): raw[i + 32 : i + 32 + PROFILE]
        for i in range(0, len(raw), PROFILE + 32)
    }


def write_profiles(path, profiles):
    raw = b"".join(bytes.fromhex(k) + profiles[k] for k in sorted(profiles))
    path.write_bytes(lzma.compress(raw, preset=4))


def csv_bytes(rows):
    stream = io.StringIO()
    csv.writer(stream, lineterminator="\n").writerows(rows)
    return stream.getvalue().encode()


TRACE_COLUMNS = ("path", "role", "packed_sha256", "observed_range_min_max_by_attempt")


def read_records(path):
    rows = list(csv.reader(io.StringIO(path.read_text())))
    assert tuple(rows[0]) == TRACE_COLUMNS
    return [tuple(row) for row in rows[1:]]


def bits(a, b):
    if a == 0:
        return "zero"
    k = b.bit_length() - a.bit_length()
    assert k >= 0
    k -= int(a << k > b)
    assert (a << k) <= b < (a << (k + 1))
    return k


@cache
def retry(cost):
    assert cost >= 0
    t = min(cost, DEN)
    if t == DEN:
        return (t, 0, N * UNIT, up(EARLY * N * UNIT, 1))
    a = t**N
    num = POWER - a
    den = (POWER // DEN) * (DEN - t)
    return (
        t,
        bits(a, POWER),
        up(num * UNIT, den),
        up(num * UNIT * EARLY.numerator, den * EARLY.denominator),
    )


def price_threshold(k):
    left, right = 0, DEN
    while right - left > 1:
        mid = (left + right) // 2
        if mid**N << k <= POWER:
            left = mid
        else:
            right = mid
    assert left**N << k <= POWER < right**N << k
    return left


def measure(data):
    assert len(data) == PROFILE
    e = struct.unpack_from("<5904H", data)
    assert max(e[:5712]) <= 14336 and max(e[5712:]) <= 224
    hist = data[11808:]
    direct = direct_cap = rotate = rotate_cap = large = empty = miss = tail = 0
    v_max = actual_max = two_misses = 0
    for j in range(512):
        chosen = 3312 + 8 * (160 + (j // 8 + 2) % 64)
        member = chosen + j % 8
        assert 4592 <= member < 5104 and member % 512 == j
        start = (member - 4592) * 17
        h = hist[start : start + 17]
        assert sum(h) == 128 and sum(i * i * n for i, n in enumerate(h)) == e[member]
        blank = not any(e[chosen : chosen + 8])
        available = not blank and angular_ok(h)
        empty += blank
        miss += not (available or blank)
        d = DIRECT12 if j < 80 else DIRECT11
        a = sum(e[j::512])
        v = sum(e[j:5712:512]) + VIRTUAL[j]
        assert a <= v
        v_max = max(v_max, v)
        actual_max = max(actual_max, a)
        direct += price(d, a)
        direct_cap += price(d, v)
        p = price(d, a)
        c = price(d, v)
        if available:
            p = min(p, price(SINGLE, a))
            c = min(c, price(SINGLE, v))
        rotate += p
        rotate_cap += c
        cutoff = (58100 if blank else 59900) if j < 80 else (53150 if blank else 54800)
        large += v > cutoff
        coarse = DEN if v > 72000 else 10266216726 if v > cutoff else BASE[j]
        two_misses += c > coarse
        tail += max(c, coarse)
    if not two_misses and v_max <= 72000 and large <= 2:
        assert tail <= 498871378112
    return {
        "physical_energy": sum(e),
        "physical_max": actual_max,
        "binary_cap_max": v_max,
        "empty_columns": empty,
        "angular_fallbacks": miss,
        "two_tail_repairs": two_misses,
        "large_columns": large,
        "first": int(v_max > 72000),
        "third": int(large >= 3),
        "direct": direct,
        "direct_cap": direct_cap,
        "rotate": rotate,
        "rotate_cap": rotate_cap,
        "two_tail": tail,
    }


SCORES = ("direct", "direct_cap", "rotate", "rotate_cap", "two_tail")


def summary(records, profiles):
    assert {row[2] for row in records} == set(profiles)
    assert len(records) == len({row[0] for row in records})
    observed = Counter()
    for label, count in sorted(Counter(row[1] for row in records).items()):
        distinct = len({row[2] for row in records if row[1] == label})
        print("role", label, count, distinct)
    for _, label, _, ranges in records:
        pairs = [tuple(map(int, x.split("/"))) for x in ranges.split()]
        if label in ("paired-simulation", "reported-verified"):
            passed = [lo >= -528 and hi <= 495 for lo, hi in pairs]
            assert pairs and passed == [False] * (len(pairs) - 1) + [True]
            observed[len(pairs)] += 1
    print("first-passing recorded counts", sorted(observed.items()))
    print("all records, distinct packed inputs", len(records), len(profiles))
    for k in (128, 136, 149):
        print("maximum table numerator for retry at", k, "bits", price_threshold(k))
    print("angular majorants in trillionths", check_angular())
    rows = []
    for key, data in sorted(profiles.items()):
        row = {"packed_sha256": key, **measure(data)}
        for score in SCORES:
            u, bits_cap, w, combined = retry(row[score])
            assert u == min(DEN, row[score])
            row[score + "_bits"] = bits_cap
            row[score + "_weight_nano"] = w
            row[score + "_through3_nano"] = combined
        rows.append(row)
    for col in (
        "physical_energy",
        "physical_max",
        "binary_cap_max",
        "angular_fallbacks",
        "two_tail_repairs",
        "large_columns",
        "first",
        "third",
    ):
        print(
            col,
            "max",
            max(r[col] for r in rows),
            "nonzero",
            sum(r[col] > 0 for r in rows),
        )
    for score in SCORES:
        worst = max(rows, key=lambda x: x[score])
        print(
            score,
            *retry(worst[score]),
            next(name for name, _, key, _ in records if key == worst["packed_sha256"]),
        )
    print("coarse cap with up to two large columns", *retry(498871378112))
    print("admission floor 1/40", *retry(DEN * 39 // 40))
    print("no positive admission floor", *retry(DEN))
    return csv_bytes([tuple(rows[0]), *[tuple(r.values()) for r in rows]])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--ext", type=Path)
    parser.add_argument("--s11", type=Path)
    parser.add_argument("--w6", type=Path)
    parser.add_argument("--write", type=Path)
    parser.add_argument("--witness", type=Path)
    args = parser.parse_args()
    if args.witness:
        check_angular()
        record = measure(make_profile(args.witness.read_bytes()))
        print(record)
        for score in SCORES:
            print(score, *retry(record[score]))
        return
    directory = args.write if args.write else HERE
    traces = directory / "l3retry.traces.csv"
    archive = directory / "l3retry.profiles.xz"
    results = directory / "l3retry.scores.csv"
    roots = {"ext": args.ext, "s11": args.s11, "w6": args.w6}
    if any(roots.values()):
        assert all(roots.values())
        records, profiles = extract(roots)
        if args.write:
            directory.mkdir(parents=True, exist_ok=True)
            traces.write_bytes(csv_bytes([TRACE_COLUMNS, *records]))
            write_profiles(archive, profiles)
        else:
            assert records == read_records(traces)
            assert profiles == read_profiles(archive)
    else:
        assert not args.write
        records = read_records(traces)
        profiles = read_profiles(archive)
    data = summary(records, profiles)
    if args.write:
        results.write_bytes(data)
    else:
        assert data == results.read_bytes()


if __name__ == "__main__":
    main()
