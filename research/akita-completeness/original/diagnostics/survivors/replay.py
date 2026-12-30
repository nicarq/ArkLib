import re
import subprocess
import sys
from pathlib import Path

assert __debug__
_HERE = Path(__file__).resolve().parent


def _replay(directory=_HERE, baseline="39b579a35", count=50):
    methods = (directory / "methods.tsv").read_text().splitlines()
    ledger = (directory / "README.md").read_text()
    assert len(methods) == len({line.split("\t")[1] for line in methods}) == count
    reports = set()
    for n, line in enumerate(methods, 1):
        tag = f"{n:02d}"
        assert line.startswith(tag + "\t")
        assert f"| {(n + 2) // 3} | [{tag}]({tag}.md) |" in ledger
        note = (directory / f"{tag}.md").read_text()
        assert all(t in note.lower() for t in ("denseon", "graphify", baseline))
        blocks = re.findall(r"```python\n(.*?)```", note, re.S)
        assert len(blocks) == 1 and "assert " in blocks[0]
        assert blocks[0] not in reports
        reports.add(blocks[0])
        print(tag, note.splitlines()[0], flush=True)
        subprocess.run([sys.executable, "-I", "-B", "-"], input=blocks[0],
                       cwd=directory.parent, text=True, check=True)


if __name__ == "__main__":
    _replay()
