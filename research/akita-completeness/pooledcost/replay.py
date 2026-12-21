import argparse
import json
import sys
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path

from fresh import CASES, DRAWS

SRC = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SRC / "collective"))
import pack

S = 512 * 10**9
G = S - F(3, 5) * 509958579976
A = F(3, 5)
B = F(37, 25000)
FACTOR = F(200, 199)
K = S - G / 100


def unpack(packed):
    z = [0] * 128
    for k in range(16):
        z[4 * k] = packed[k]
        z[64 + 4 * k] = packed[k + 64]
        for b in range(1, 4):
            u, v = packed[k + 16 * b], packed[k + 64 + 16 * (4 - b)]
            assert (u - v) % 2 == 0
            z[4 * k + b] = (u - v) // 2
            z[64 + 4 * k + 4 - b] = (u + v) // 2
    assert min(z) >= -8 and max(z) <= 7
    energies = [(1 if i % 4 == 0 else 2) * x**2 for i, x in enumerate(z)]
    return sum(energies[:64]), sum(energies[64:])


def prices(path):
    levels, cells, columns = json.loads(path.read_text())
    assert sha256(json.dumps([levels, cells]).encode()).hexdigest() == (
        "1b403d6fc1592cc5ae09974e4ec02e137c8ceafaa568f48a6db9476aaca4c73c"
    )
    assert columns == [0] * 80 + [1] * 160 + [2] * 32 + [3] * 240
    assert [m[0] for m in cells] == [3890937, 4700020, 2346248, 2322353]
    assert all(p == sorted(p) and len(p) == 14337 for p in cells)
    return levels, cells, columns


def centered(data, cells, columns):
    import mixture

    half = [unpack(data[128 * i : 128 * (i + 1)]) for i in range(3312, 5712)]
    means = []
    for line in (SRC / "collective/mixture.log").read_text().splitlines()[1:5]:
        means.append(tuple(map(int, line.split()[-3:])))
    result = F(0)
    for block in range(30):
        rows, split, _ = mixture.counts(block)
        for r in range(10):
            start = 80 * block + 8 * r
            if not any(a + b for a, b in half[start : start + 8]):
                continue
            for d in range(8):
                k = start + d
                a, b = half[k]
                i = columns[(3312 + k) % 512]
                whole, doubled, quartic = means[i]
                p = cells[i]
                if r < rows:
                    result += p[a + b] - whole
                elif r < rows + split:
                    result += F(p[2 * a] + p[2 * b], 2) - doubled
                else:
                    result += F(mixture.quartic(i, a + b), mixture.DEN) - quartic
    return result


def physical(folder, count, cells, columns):
    others = []
    for r in range(DRAWS):
        key = f"scatter{count}-{r}"
        data = memoryview((folder / f"{key}.bin").read_bytes()).cast("b")
        images = pack.energies(folder, key)
        groups = [images[(j - 3312) % 512 :: 512] for j in range(512)]
        if r == 0:
            offset = centered(data, cells, columns)
            keep = groups
        assert groups == keep
        sums = [0] * 512
        for idx in range(6144):
            part = data[128 * idx : 128 * idx + 128]
            lo, hi = unpack(part)
            assert lo + hi == sum(x * x for x in part)
            sums[idx % 512] += lo + hi
        others.append([u - sum(g) for u, g in zip(sums, groups, strict=True)])
    return case(keep, others, offset)


def case(images, rest, offset, passing=None):
    return {
        "images": images,
        "rest": rest,
        "numerator": offset.numerator,
        "denominator": offset.denominator,
        "passing": [True] * 4 if passing is None else passing,
    }


def cases(folder, cells, columns):
    for count, _ in CASES:
        yield f"scatter{count}", physical(folder, count, cells, columns)
    empty = [[0] * (4 if i == 1 else 5) for i in columns]
    high = [[14336] * len(g) for g in empty]
    zeros = [0] * 512
    rising = [j * 317 for j in range(512)]
    transitions = [33149, 33500, 33501, 33549, 33550, 33551, 142500, 142501] * 64
    spikes = [zeros, [33550, 33500] * 256, rising, transitions]
    yield "empty", case(empty, [zeros] * 4, F(0))
    yield "disabled", case(high, spikes, F(0))
    yield "stops", case(empty, spikes, F(0), [False] * 4)
    yield "order", case(empty, spikes, F(0), [True, True, False, False])
    for x in (-301, 0, 799, 800, 801, 989, 990, 991):
        yield (
            f"x{x}",
            case(empty, spikes, F(x, 1000) * G / A, [True, False, True, True]),
        )


def original(record, tables):
    levels, cells, columns = tables
    W = []
    base = []
    for i, energies in zip(columns, record["images"], strict=True):
        m = len(energies)
        assert m == (4 if i == 1 else 5)
        total = sum(energies)
        W.append(min(sum(cells[i][e] for e in energies), m * cells[i][total // m]))
        base.append(total)
    v = sum(W)
    a, b = A * v, B * v
    x = A * F(record["numerator"], record["denominator"]) / G
    bills, P, Y = [], [], []
    for passed, delta in zip(record["passing"], record["rest"], strict=True):
        energy = [s + z for s, z in zip(base, delta, strict=True)]
        assert min(energy) >= 0
        total = [levels[min(2850, -(-u // 50))] for u in energy]
        bills.append(total)
        p = max(0, min(S, sum(total)) - a)
        P.append(p if passed and a <= K else 0)
        Y.append(min(S, sum(total)) if passed and a <= K else 0)
    raw = F(sum(P), 4)
    avg = F(sum(Y), 4)
    var = F(sum(y * y for y in Y), 4) - avg**2
    u = FACTOR * max(raw - b, 0)
    if x >= F(99, 100):
        mult, d = 0, 0
    elif x <= F(4, 5):
        mult, d = 1 / (1 - x), u / (G * (1 - x))
    else:
        mult, d = 5, 5 * u / G
    z = [min(a / 2, y) for y in Y]
    mu = sum(z, F(0)) / 4
    variance = sum((w - mu) ** 2 for w in z) / 4
    estimate = mult * FACTOR / G * (avg - mu + variance / (4 * (a - mu)))
    assert d <= estimate and all(p == max(0, y - a) for p, y in zip(P, Y, strict=True))
    return [
        W,
        *bills,
        [v, x, mult, a, b, raw, avg, var, d, F(3, 7) * d, estimate],
        P,
        Y,
    ]


def witness(tables):
    levels, cells, columns = tables
    v = sum((4 if i == 1 else 5) * cells[i][0] for i in columns)
    p = F(14, 297)
    a = A * v
    energy = 7 * 128 * 9**2
    high = levels[(energy + 49) // 50]
    z = F(387, 193) * a
    assert (v, high, z) == (7726610880, 13265443844, F(1794119046336, 193))
    assert levels[0] == 0 and a < z <= high < S and a < K
    mean = p * z
    variance = p * (1 - p) * z**2
    residual = max(0, p * (high - a) - B * v) - p * (high - z)
    quote = 10**9 * residual * (a - mean) / variance
    assert mean < a and 225199388 < quote < 225199389
    print("synthetic lower witness", v, high, z, quote)


def run(folder, tariffs, answers):
    tables = prices(tariffs)
    catalog = dict(cases(folder, *tables[1:]))
    if answers is None:
        payload = {
            "cost": tables[0],
            "cell": tables[1],
            "cases": list(catalog.values()),
        }
        (folder / "readings.json").write_text(json.dumps(payload))
        return
    witness(tables)
    observed = iter(answers.read_text().splitlines())
    for key, record in catalog.items():
        reference = original(record, tables)
        for i, want in enumerate(reference):
            actual = list(map(F, next(observed).split()))
            assert actual == want, (key, i, len(actual), len(want))
        v, x, mult, a, b, raw, mu, var, d, *_ = reference[5]
        assert v >= 7726610880
        if key == "order":
            assert d == 0 < sum(max(0, p - b) for p in reference[6])
        if key in ("disabled", "stops"):
            assert raw == mu == 0
        if key in ("x800", "x989"):
            assert d > 1 and mult == 5
        if key == "x990":
            assert d == 0 and raw > b
        print(key, "V", v, "x", f"{float(x):.9f}", "E[P]", raw, "D", d)
        if key.startswith("scatter"):
            assert mu < a
            print("  mean", mu, "variance", var, "gap", a - mu)
    assert next(observed, None) is None
    print("matched", len(catalog), "cases and", 512 * len(catalog) * 5, "column prices")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser()
    parser.add_argument("folder", type=Path)
    parser.add_argument("tariffs", type=Path)
    parser.add_argument("answers", type=Path, nargs="?")
    run(**vars(parser.parse_args()))
