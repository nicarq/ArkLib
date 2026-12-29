import sys
from pathlib import Path

sys.path.extend(
    str(Path(__file__).resolve().parents[1] / d) for d in ("terminal", "l3")
)
from fractions import Fraction as F
from math import comb

from raw import columns, moment


def marks():
    for i in range(32):
        C = columns(16 * i)
        assert len(C) == 24
        for d in range(11):
            yield tuple(
                int(
                    1 < c < 254
                    and (8 * c + d) % 11 < 8
                    and not C.intersection(range(c - 2, c + 3))
                )
                for c in range(256)
            )


if __name__ == "__main__":
    X = set(marks())
    for lost in range(-2, 8):
        cut = 6 if lost != 6 else 5
        z = min(
            moment(
                tuple(
                    22 * v
                    for c, v in enumerate(x)
                    if c >> cut & 1 == a and (lost < 0 or c >> lost & 1 == b)
                    for _ in range(8 if lost == -2 else 16)
                ),
                1,
            )
            for a in (0, 1)
            for b in (0, 1)
            for x in X
        )
        print(lost, z / 8)
        assert z >= 8 * (352 if lost == -1 else 267)
    q = 2**32 - 99
    Q = q**4
    failure = 4 * F(comb(12, 2), Q**2) + 512 * 2 * 43 * 128 * (Q - 1) * F(
        Q - 1, Q - 2
    ) ** 12 * (F(1, 2**352) + F(24, Q * 2**267))
    assert failure < F(1, 2**196)
    density = (
        F("1.01")
        * F(1024, 1023)
        * F(1)
        / (1 - F(99, 2**32) * (2**21 + 45 * 2048 + 2047 + 43 * 512))
    )
    assert density < F("1.10")
    assert 2 * F(1, 2**180) + failure < F(1, 2**168)
