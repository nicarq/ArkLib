import math
import os
from fractions import Fraction as F
from pathlib import Path


def verify():
    curve = [
        int(s)
        for s in (Path(os.environ["SRC"]) / "pooledcost" / "separate" / "curve.txt")
        .read_text()
        .split()
    ]
    assert len(curve) == 53
    for s in Path("summary.log").read_text().splitlines():
        _, label, m, x, _, balance, _, a, _, joint = s.split()
        i, j = divmod(int(a), 20)
        g = F((20 - j) * curve[i] + j * curve[i + 1], 20 * 100000)
        raw = 1 + F(200, 199) * (F(10**9, 65536) + g * int(m))
        assert math.ceil(raw) == int(joint)
        assert (
            int(balance) + int(x) == 3964740
            and 1 + F(200, 199) * (F(10**9, 65536) + 3964740) <= 4000000
        )
        if label == "D47":
            print("D47 direct interpolation", g, math.ceil(raw))
    print("Price interpolation independently checked at every summary threshold")


if __name__ == "__main__":
    verify()
