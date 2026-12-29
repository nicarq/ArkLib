import os
import subprocess
from fractions import Fraction as F
from itertools import accumulate
from pathlib import Path
from tempfile import TemporaryDirectory

import dense_law
import fractional
import physical
from shared import _read

assert __debug__
U = 1 << 36


def _proxy():
    keys = dense_law.grid_key(0)
    p = dense_law.unpack(sum(dense_law.image(k, 31) for k in keys), 50, 98 + 31 * 9)
    two = dense_law.mul(p, p)
    four = dense_law.mul(two, two)
    for law in [four, dense_law.mul(four, p)]:
        c = list(accumulate(law, initial=0))

        def tail(s, c=c):
            def at(z):
                return c[min(len(c) - 1, max(0, z + len(c) // 2))]

            return c[-1] - at(495 - s) + at(-529 - s)

        for s in range(2977):
            yield (tail(s) + tail(-s)) * U // (2 * c[-1])


def _run(work):
    physical.sample(work, 8192)
    subprocess.run(
        [
            os.environ.get("CXX", "c++"),
            "-std=c++20",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            Path(__file__).with_suffix(".cpp"),
            "-o",
            "response_test",
        ],
        check=True,
        cwd=work,
    )
    out = subprocess.check_output(
        [work / "response_test"],
        input=" ".join(map(str, _proxy())),
        text=True,
        cwd=work,
    )
    data = [list(map(int, line.split())) for line in out.splitlines()]
    assert len(data) == 8192
    fractional._replay(work)
    assert _read(work / "counts.i32", "i").tolist() == [z[-1] for z in data]

    def weights(t, e, k, v, _):
        return [
            U,
            U * (t <= 6),
            U * (e <= 7900 * 65536),
            U * (k <= 550),
            U * (v <= U),
            min(U, max(0, 3 * U // 2 - v)),
        ]

    for a, b in [(0, 4096), (4096, 8192)]:
        for name, w in zip(
            ["all", "paired", "energy", "large", "grid", "ramp"],
            zip(*(weights(*row) for row in data[a:b]), strict=True),
            strict=True,
        ):
            g = F(sum(w), U * (b - a))
            saving = F(
                sum(k * (1 - row[-1]) for k, row in zip(w, data[a:b], strict=True)),
                U * (b - a),
            )
            print(
                a,
                name,
                "weight, saving (millionths)",
                g * 10**6 // 1,
                saving * 10**6 // 1,
            )


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        fractional._replay(work)
        _run(work)
