import struct
import sys
from math import cos, pi, sin
from pathlib import Path


def read(fn):
    data = struct.unpack("<" + "i" * (12 * 63), Path(fn).read_bytes())
    return [data[r * 63 + 1 : r * 63 + 63 : 2] for r in range(12)]


def bound(rows):
    def peak(row, f):
        X = [complex(cos(i * f * pi / 128), sin(i * f * pi / 128)) for i in row]
        return max(
            abs(sum(v if (u.conjugate() * v).imag >= 0 else -v for v in X)) ** 2
            for u in X
        )

    S = [[peak(r, f) for f in range(1, 128, 2)] for r in rows[6:]]
    D = 4 * max(sum(v) for offset in [0, 1] for v in zip(*S[offset : offset + 5]))
    tr = max(
        1664
        * sum(
            sum((j + h) % 128 in r for r in rows[idx : idx + n] for j in r) ** 2
            for h in range(128)
        )
        / (12152 * n)
        for idx, n in [(6, 5), (7, 4), (7, 5)]
    )
    return D, tr


if __name__ == "__main__":
    for fn in sys.argv[1:]:
        print(fn.split("/")[-2], *[round(v, 2) for v in bound(read(fn))])
