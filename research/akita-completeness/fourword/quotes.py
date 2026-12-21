import argparse
import subprocess
import sys
from fractions import Fraction as F
from math import ceil
from pathlib import Path

from grid import CREDIT, CUTOFF, GAP, Guide, S, joint, scalar
from probe import Q, differences, span

SRC = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SRC / "pooledcost"))
from fresh import CASES, DRAWS, challenges, instance, stream
from replay import prices, unpack


def mask_capture(count, seed):
    instance(seed, seed + 83, count)
    masks, points = Path("masks"), Path("points")
    masks.write_bytes(masks.read_bytes()[:-3840] + challenges(seed + 409)[-3840:])
    points.write_bytes(points.read_bytes()[: 85 * 16] + stream(seed + 409)[85 * 16 :])
    subprocess.run(["./capture"], check=True)
    for name in ["s2", "digits", "open"]:
        Path(f"scatter{count}.{name}").write_bytes(Path(name).read_bytes())


def check_fixed(data):
    assert len(data) == 30 * 1024 * 128
    fixed = 0
    for b in range(30):
        block = data[b * 131072 : (b + 1) * 131072]
        for a in range(16):
            rows = span(differences(block, a), Q)
            for i in range(8):
                if not any(v[i] for v in rows):
                    fixed += 1
                    assert block[a + 16 * i] == 0
    return fixed


def preprice(packed, tariffs, bands):
    assert len(packed) == 6144 * 128
    energies = [
        sum(x * x for x in packed[k * 128 : (k + 1) * 128]) for k in range(6144)
    ]
    bases = []
    v = 0
    for j, i in enumerate(bands):
        group = [energies[k] for k in range(j, 6144, 512) if 3312 <= k < 5712]
        m = len(group)
        assert m == (4 if i == 1 else 5)
        p = tariffs[i]
        v += min(m * p[sum(group) // m], sum(p[x] for x in group))
        binary = [energies[k] for k in range(j, 6144, 512) if k >= 5712]
        assert len(binary) == int(j >= 80)
        cap = 224 * int(80 <= j < 272)
        assert sum(binary) <= cap
        base = sum(energies[j:3072:512]) + cap + sum(group)
        assert sum(energies[j::512]) <= base + (energies[j + 3072] if j < 240 else 0)
        bases.append(base)
    return bases, v


def trace(path):
    return memoryview(Path(path).read_bytes()).cast("b")


def check_opening(data, digits):
    assert len(digits) == 240 * 128
    for j in range(240):
        part = data[(3072 + j) * 128 : (3073 + j) * 128]
        e = sum(
            (1 if i % 4 == 0 else 2) * d * d
            for i, d in enumerate(digits[j * 128 : (j + 1) * 128])
        )
        assert sum(unpack(part)) == e


def rate(x, v):
    return ceil(10**9 * x / v)


def obligation(quote, v):
    return ceil(10**9 * F(5 * 200, 199) / GAP * max(0, quote - CREDIT * v))


def evaluate(folder, path, fresh):
    levels, cells, bands = prices(path)
    guide = Guide(levels)
    for n, seed in CASES:
        if fresh:
            mask_capture(n, seed)
        fixed = check_fixed(trace(folder / f"scatter{n}.s2"))
        print(n, "fixed", fixed)
        for i in range(DRAWS):
            raw = trace(folder / f"scatter{n}-{i}.bin")
            if i == 0:
                check_opening(raw, trace(folder / f"scatter{n}.digits"))
            bases, v = preprice(raw, cells, bands)
            a = F(3, 5) * v
            assert a <= CUTOFF
            old = scalar(guide, bases, a)
            new = joint(guide, bases, a)
            assert 0 <= new <= S - a
            print(
                "mask",
                n,
                i,
                "V",
                v,
                "scalar",
                rate(old, v),
                "joint",
                rate(new, v),
                "residual",
                obligation(new, v),
                flush=True,
            )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser()
    parser.add_argument("folder", type=Path)
    parser.add_argument("path", type=Path)
    parser.add_argument("--fresh", action="store_true")
    evaluate(**vars(parser.parse_args()))
