"""Pack the integer inputs to charge.py from the staged histories and sparse/data."""
import importlib.util
import json
import lzma
import sys
from functools import cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
DIRS = dict(reversed(line.split()) for line in (HERE / "histories.txt").read_text().splitlines())
SNAPSHOT = HERE / "fixtures.json.xz"


@cache
def opening_module():
    spec = importlib.util.spec_from_file_location("column_opening", HERE / "opening.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def rebuild(staged, name):
    d = staged / DIRS[name]
    cols = json.loads((staged / "sparse/data" / (name + ".json")).read_text())
    par = [list(map(int, line.split())) for line in (d / (name + ".par")).read_text().splitlines()]
    assert [p[0] for p in par] == list(range(512))
    for c in cols:
        assert par[171 * c["j"] % 512][1:] == c["par"]
    source = (d / (name + ".source")).read_bytes()
    assert len(source) == 30 * 1024 * 128
    if name == "zero_s0":
        assert not any(source) and not any(map(int, (d / (name + ".images")).read_text().split()))
    cell = HERE / "mod8" / (name + ".cell")
    empty = []
    if cell.exists():
        for line in cell.read_text().splitlines():
            i = int(line.split()[0])
            assert 0 <= i < 512
            for b in range(30):
                start = (b * 1024 + i + 512) * 128
                assert source[start:start + 128] == bytes(128)
            empty.append(i)
    return cols, opening_module().opening(str(d), name), empty


@cache
def saved():
    with lzma.open(SNAPSHOT, "rt") as stream:
        data = json.load(stream)
    assert data.keys() == DIRS.keys()
    return data


def inputs(staged, name):
    cols, ops, empty = saved()[name] if staged is None else rebuild(staged, name)
    assert [c["j"] for c in cols] == list(range(512))
    assert all(len(c["par"]) == 9 for c in cols)
    assert len(ops) == 240 and all(len(op) == 5 and min(op) >= 0 for op in ops)
    return cols, ops, empty


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    directory, output = map(Path, sys.argv[1:])
    data = {name: inputs(directory, name) for name in sorted(DIRS)}
    with lzma.open(output, "xt", preset=4) as stream:
        json.dump(data, stream, sort_keys=True, separators=(",", ":"))
    print(f"Packed {len(data)} histories.")
