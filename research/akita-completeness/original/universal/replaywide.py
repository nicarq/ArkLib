import argparse
import array
import subprocess
from ast import literal_eval
from functools import cache
from pathlib import Path

import frequency as freq
import m5 as mm
import propagate as pp
from lag import evaluate
from masks5 import vector
from propagate import up

assert __debug__
cosines = literal_eval(
    (mm.orig / "Roots.lean").read_text().split("#", 1)[1].split("end", 1)[0].strip()
)
assert len(cosines) == 256
fc = cache(freq.bound)


def params(folder):
    d = array.array("i", (folder / "L2_n0_mask").read_bytes())
    masks = []
    for r in range(24, 29):
        c = [0] * 128
        for a in range(31):
            c[d[63 * r + 1 + 2 * a]] = d[63 * r + 2 + 2 * a]
        masks.append(c)
    assert all(sum(abs(t) for t in c) == 31 for c in masks)
    for k in range(1, 65):
        assert sum(abs(c[j] * c[j - k]) for c in masks for j in range(128)) <= (
            134 if k == 64 else 112
        )
    K = up(
        max(
            sum(
                (
                    abs(sum(c[j] * cosines[(a + b * j * k) % 256] for j in range(128)))
                    + 31
                )
                ** 2
                for a, b in ((0, 1), (64, -1))
                for c in masks
            )
            for k in range(1, 128, 2)
        ),
        1 << 96,
    )
    vec = [vector(masks, i) for i in range(128)]

    def dot(a, b, h, l):
        return ((a & h) | (b & l)).bit_count() - ((a & l) | (b & h)).bit_count()

    v = 0
    for i, (a, b, c, d, e) in enumerate(vec):
        for j, (h, l, p, q, r) in enumerate(vec[:i]):
            if i - j == 64:
                continue
            u = abs(
                dot(a, b, h, l)
                + 2 * (dot(c, d, h, l) + dot(a, b, p, q))
                + 4 * dot(c, d, p, q)
            )
            v += 2 * (1 + (j % 4 != 0)) * (1 + (i % 4 != 0)) * fc(620 - e - r, u)
    return 188648 + up(v, freq.D), K


def run(p, binary):
    if not (p / "L2_n0_z.i32").exists():
        return
    data = [
        tuple(map(int, row.split()))
        for row in subprocess.check_output([binary, str(p)], text=True).splitlines()
    ]
    v, k = params(p)
    V = max(450, up(v, 50000) * 50)
    K = max(700, up(k, 100) * 100)
    rounded = [(250 * up(pp.sqrt_up(n), 500), o) for n, o in data]
    e = evaluate(rounded, V, K)
    print(
        p.name,
        v,
        k,
        max(n for n, o in rounded),
        max(o for n, o in rounded),
        float(e),
        flush=True,
    )
    return e


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("binary", type=Path)
    parser.add_argument("records", type=Path)
    args = parser.parse_args()
    vals = [
        e
        for p in sorted(args.records.iterdir())
        if (e := run(p, args.binary.resolve())) is not None
    ]
    print("min margin", len(vals), float(min(vals) - 141))
