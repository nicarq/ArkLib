import sys
from fractions import Fraction as F
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "terminal"))
from raw import moment

assert __debug__


def columns(j):
    return {
        (64 * r + k) // 3
        for r in range(12)
        if (r + j) % 3 == 0 and r != 6
        for k in range(j, 64, 3)
    }


def case(j, d, lost, cut):
    F = columns(j)

    def ok(c):
        return int(
            1 < c < 254
            and (8 * c + d) % 11 < 8
            and not F.intersection((c - 2, c - 1, c, c + 1, c + 2))
        )

    return min(
        moment(
            tuple(
                22 * ok(c)
                for c in range(256)
                if c >> cut & 1 == w and (lost < 0 or c >> lost & 1 == z)
                for k in range(8 if lost == -2 else 16)
            ),
            1,
        )
        for w in (0, 1)
        for z in (0, 1)
    )


def check():
    q = 2**32 - 99
    Q = q**4
    for j in range(3):
        assert len(columns(j)) in (66, 84)
        for lost in range(-2, 8):
            cut = 2 if lost != 2 else 3
            z = min(case(j, d, lost, cut) for d in range(11))
            print(j, lost, z, flush=True)
            assert z >= 8 * (370 if lost == -1 else 240)
    b = 4 * F(comb(12, 2), Q**2)
    d = (Q - 1) * F(Q - 1, Q - 2) ** 12
    error = b + 512 * 2 * 30 * 128 * d * (F(1, 2**370) + F(24, Q * 2**240))
    assert 3 * F("1.05") * F("1.01") * error < F(1, 2**200)
    assert F("1.05") * F("1.01") * F("1.000000005") * F(1024, 1023) * F(2**32, q) ** (
        61 * 2048 + 30 * 512
    ) < F("1.07")


if __name__ == "__main__":
    check()
