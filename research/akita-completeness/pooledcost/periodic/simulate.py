from hashlib import shake_256
from math import comb
import os
from pathlib import Path
import subprocess
import sys

root = Path(os.environ["SRC"])
sys.path[:0] = [str(root / "denseb"), str(root / "selectors")]
from masks import colex, challenges
from tape import tape
from point import stream


def masks(key):
    out = bytearray()
    for level, count in enumerate((1024, 110, 30)):
        n, a, b = (128, 31, 0) if level else (64, 31, 10)
        bits = (comb(n, a) * comb(n - a, b)).bit_length() - 1 + a + b
        label = b"fp32-n30/ideal-mask/test/" + str(key).encode("ascii") + bytes([level])
        raw = int.from_bytes(shake_256(label).digest((bits * count + 7) // 8), "little")
        for j in range(count):
            raw, v = divmod(raw, 1 << bits)
            rank, signs = divmod(v, 1 << (a + b))
            rb, ra = divmod(rank, comb(n, a))
            ones = sorted(colex(ra, n, a))
            rest = sorted(set(range(n)) - set(ones))
            twos = sorted(rest[k] for k in colex(rb, n - a, b))
            row = bytearray(n)
            for i, pos in enumerate(ones + twos):
                row[pos] = ((1 + (i >= a)) * (1 - 2 * ((signs >> i) & 1))) % 256
            out.extend(row)
    original = challenges(key)
    assert original[65536:] == out[65536:]
    assert [abs(x) for x in memoryview(original).cast("b")] == [
        abs(x) for x in memoryview(out).cast("b")
    ]
    return out


def run(value, name, key, query, draw, mode=""):
    fixture = tape(key)
    Path("fixture").write_bytes(fixture)
    points = bytearray(stream(key))
    points[: 30 * 16] = stream(query)[: 30 * 16]
    points[80 * 16 :] = stream(draw)[80 * 16 :]
    if mode == "mask-only":
        points[80 * 16 :] = stream(key)[80 * 16 :]
    if mode == "tensor-stop":
        points[58 * 16 : 59 * 16] = bytes(16)
        points[80 * 16 : 81 * 16] = (1).to_bytes(16, "little")
    Path("points").write_bytes(points)
    mask = masks(key)
    mask[65536 + 110 * 128 :] = masks(draw)[65536 + 110 * 128 :]
    if mode == "l0-stop":
        mask[:65536] = bytes([1] * 31 + [2] * 10 + [0] * 23) * 1024
    Path("masks").write_bytes(mask)
    subprocess.run(["./sample", str(value), name], check=True)
    print(
        name,
        value,
        key,
        query,
        draw,
        mode,
        Path(name + ".status").read_text().strip(),
        flush=True,
    )


if __name__ == "__main__":
    run(1, "one", 0, "zero", 0)
    run(1, "same", 0, 7, 0)
    run(1, "other", 0, 7, 1)
    run(1, "mask", 0, 7, 1, "mask-only")
    run(1, "tensor", 0, 7, 0, "tensor-stop")
    run(-64, "stopped", 1, "zero", 1, "l0-stop")
    run(1735648294, "full", 1, 9, 3)
    run(0, "empty", 2, 2, 4)
