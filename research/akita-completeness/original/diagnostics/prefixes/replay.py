import runpy
from pathlib import Path

assert __debug__
_HERE = Path(__file__).resolve().parent


def _run():
    rows = (_HERE / "discovery.tsv").read_text().splitlines()[1:]
    assert len(rows) == len({line.split("\t")[1] for line in rows}) == 10
    for n, line in enumerate(rows, 1):
        tag, query, denseon, graphify = line.split("\t")
        assert tag == f"{n:02d}" and query and denseon and graphify
    previous = runpy.run_path(str(_HERE.parent / "survivors" / "replay.py"))
    previous["_replay"](_HERE, "a2d3d36bf", count=10)


if __name__ == "__main__":
    _run()
