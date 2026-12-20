from fractions import Fraction as F
from math import ceil
from os import environ
from pathlib import Path

HERE = Path(__file__).resolve().parent
SRC = Path(environ.get("SRC", HERE.parent)).resolve()


def inputs():
    profiles = {}
    for section in (
        (SRC / "splitprice" / "split.log")
        .read_text()
        .split("split, center, weights ")[1:]
    ):
        count = int(section.split()[0])
        lines = section.splitlines()
        base = int(
            next(row for row in lines if row.startswith("price and losses")).split()[-1]
        )
        scale, fee, tail = 10**6, 0, 0
        corrections = (0, 0, 0, 0)
        if count:
            scale, fee, tail = map(
                int,
                next(
                    row for row in lines if row.startswith("multiplier in ppm")
                ).split()[-3:],
            )
            corrections = tuple(
                map(
                    int,
                    next(
                        row for row in lines if row.startswith("cell corrections")
                    ).split()[-4:],
                )
            )
        profiles[count] = base, scale, fee, tail, corrections
    assert list(profiles) == [0, 1, 4]
    return profiles


def prices():
    rows = [
        row.split()
        for row in (HERE / "prices_one.log").read_text().splitlines()
        if "response base" in row
    ]
    assert len(rows) == 4
    for i, row in enumerate(rows):
        assert row[0] == ("pairs", "triple")[i // 2] and row[2] == str(bool(i % 2))
        value = int(row[-1])
        results = []
        for n, (base, scale, fee, tail, extra) in inputs().items():
            response = ceil(F(scale * value, 10**6)) + fee + extra[i]
            joint = base + value + tail + extra[i]
            assert joint < 4_000_000
            results.extend((n, response, joint))
        print(*row[:3], "splits, response, joint", *results)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions.")
    prices()
