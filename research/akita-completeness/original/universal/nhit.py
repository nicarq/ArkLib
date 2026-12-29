import sys
from pathlib import Path

sys.path.extend(
    str(Path(__file__).resolve().parents[1] / d) for d in ("terminal", "l3")
)
from collections import Counter
from fractions import Fraction as F
from math import comb

from nfixed import layout
from raw import ordinary


def hits(k):
    return layout(k) - int(32 <= k < 64)


if __name__ == "__main__":
    assert Counter(hits(k) for k in range(512)) == {0: 328, 1: 168, 2: 16}
    ordinary()
    q = 2**32 - 99
    Q = q**4
    fail = 4 * F(comb(12, 2), Q**2) + 512 * 2 * 45 * 128 * (Q - 1) * F(
        Q - 1, Q - 2
    ) ** 12 * (F(1, 2**330) + F(24, Q * 2**238))
    assert fail < F(1, 2**176)
    assert F("1.01") * F(1024, 1023) * F(1) / (
        1 - F(99, 2**32) * (2**21 + 45 * 2048 + 2047 + 45 * 512)
    ) < F("1.10")
    assert F("1.10") * (2 * F(1, 2**180) + fail + F(1, Q * 2**45)) < F(1, 2**168)
    for k in range(512):
        cols = [k + 512 * i for i in range(60)]
        assert (
            8
            + sum(
                12288 + 65 * 32 <= p < 15808
                or 24128 <= p < 24576
                or 29696 <= p < 29888
                or 29920 <= p < 30048
                for p in cols
            )
            <= 14
        )
