from fractions import Fraction as F
from math import ceil
from os import environ
from pathlib import Path

from incidence_two import ATOM

HERE = Path(__file__).resolve().parent
SRC = Path(environ.get("SRC", HERE.parent)).resolve()
Q = 2**32 - 99


def placement():
    used = set()
    for b in range(60):
        for t in range(4):
            for d in range(8):
                offset = 512 * b + 128 * t
                cell = 12288 + ((offset // 256) * 8 + d) * 2 + (offset % 256) // 128
                assert cell == 12288 + 32 * b + 16 * (t // 2) + 2 * d + t % 2
                assert cell // 1024 == 12 + b // 32 and cell not in used
                used.add(cell)
    assert len(used) == 1920
    loss = F(1, 2**84) + ATOM**32 + F(1, 2**50) + F(1, 2**504) + F(256 * 33 * 12, Q**4)
    assert F(251, 250) * loss < F(1, 2**39)
    print("verified early cells", len(used), "and exceptional allowance")


def prices():
    rows = (HERE / "prices_two.log").read_text().splitlines()
    split = (
        (SRC / "splitprice" / "split.log")
        .read_text()
        .split("split, center, weights ")[1:]
    )
    assert [int(s.split()[0]) for s in split] == [0, 1, 4]
    profiles = {}
    for group in split:
        count = int(group.split()[0])
        lines = group.splitlines()
        baseline = int(
            next(x for x in lines if x.startswith("price and losses")).split()[-1]
        )
        scale, fee, tail = (10**6, 0, 0)
        corrections = 4 * (0,)
        if count:
            scale, fee, tail = map(
                int,
                next(x for x in lines if x.startswith("multiplier in ppm")).split()[
                    -3:
                ],
            )
            corrections = tuple(
                map(
                    int,
                    next(x for x in lines if x.startswith("cell corrections")).split()[
                        -4:
                    ],
                )
            )
        profiles[count] = (baseline, scale, fee, tail, corrections)
    for mode in ("universal", "quadratic", "4", "6", "8"):
        cases = [line.split() for line in rows if f"case {mode} direct" in line]
        assert len(cases) == 4
        for index, row in enumerate(cases):
            name = row[0] + "-" + ("even" if row[2] == "True" else "general")
            assert (row[0], row[2]) == (
                ("pairs", "triple")[index // 2],
                str(bool(index % 2)),
            )
            value = int(row[8])
            bounds = []
            for count, (baseline, scale, fee, tail, corrections) in profiles.items():
                charge = ceil(F(scale, 10**6) * value) + fee + corrections[index]
                joint = baseline + value + tail + corrections[index]
                assert joint < 4_000_000
                bounds.extend((count, charge, joint))
            print(name, "case", mode, "splits, D, joint", *bounds)


if __name__ == "__main__":
    placement()
    prices()
