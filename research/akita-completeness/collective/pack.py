"""Rebuild the residual-price test inputs from the staged physical images."""
from pathlib import Path
import json
import lzma
import sys

ROOT = Path(__file__).resolve().parents[1]
HISTORIES = ROOT/"columnlaw/exact/histories.txt"
SAVED = ROOT/"collective/cells.json.xz"


def energies(folder, name):
    cells = folder/(name+".images")
    if cells.is_file():
        return [int(x) for x in cells.read_text().split()]
    raw = memoryview((folder/(name+".bin")).read_bytes()).cast("b")
    assert len(raw) == 12*512*128
    return [sum(x*x for x in raw[128*i:128*(i+1)]) for i in range(3312, 5712)]


def read(staged=None):
    if staged is None:
        with lzma.open(SAVED, "rt") as inp:
            data = json.load(inp)
    else:
        data = {name: energies(staged/folder, name)
                for folder, name in map(str.split, HISTORIES.read_text().splitlines())}
    with lzma.open(ROOT/"columnlaw/exact/fixtures.json.xz", "rt") as inp:
        checked = json.load(inp)
    assert len(data) == 70 and checked.keys() == data.keys()
    for name, cells in data.items():
        cols = checked[name][0]
        assert len(cells) == 2400 and min(cells) >= 0 and max(cells) <= 14336
        assert len(cols) == 512 and all(
            row["j"] == j and sum(cells[(j-3312)%512::512]) == row["images"]
            for j, row in enumerate(cols))
    return data


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    stage, output = map(Path, sys.argv[1:])
    data = read(stage)
    with lzma.open(output, "xt", preset=4) as out:
        json.dump(data, out, sort_keys=True, separators=(",", ":"))
