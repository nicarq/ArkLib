import os
import sys
from fractions import Fraction as F
from math import ceil
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
os.environ["SRC"] = str(ROOT)
os.environ["TARIFF"] = str(Path(sys.argv[1]).resolve())
sys.path.insert(0, str(ROOT / "pairedlanes"))
import prices_mean as p


def main():
    assert p.KIND == "pairs"
    absolute = p.bound("pairs", F(1))[0]
    reference = p.kernel("pairs", 0, 2)[2] + p.LOW[2]
    second, fourth, _ = p.signed_mean(F(1))
    error = p.errors()[2] * p.t.root(p.t.DENSITY, 2, 10**8)
    assert reference == 629408
    assert p.LOW[2] == 314704
    assert error < 1 and p.errors()[1] * p.t.root(p.t.DENSITY, 2, 10**8) < 1
    assert absolute[1] - p.LOW[2] < 442000
    assert p.LOW[2] + error < 442000
    assert F(996, 1000) * reference - (absolute[1] - reference) >= 499000
    assert absolute[1] < 757000 and second <= absolute[1]
    assert fourth <= 159 * 10**10
    print(
        "reference, second deviation, signed fourth ceiling",
        reference,
        ceil(absolute[1] - reference),
        ceil(fourth),
    )
    for splits in (0, 1, 4):
        s = p.quote.total_cost(True)[24] if not splits else p.norms(splits, True)[24]
        assert s < F(228, 1000)
        print(
            "split count, centered positive norm in millionths", splits, ceil(s * 10**6)
        )


if __name__ == "__main__":
    main()
