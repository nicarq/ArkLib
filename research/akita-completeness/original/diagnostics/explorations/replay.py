import subprocess
import sys
from pathlib import Path

_HERE = Path(__file__).resolve().parent


def _replay():
    methods = (_HERE / "methods.tsv").read_text().splitlines()
    assert len(methods) == 50 and len({row.split("\t")[1] for row in methods}) == 50
    for index, method in enumerate(methods, 1):
        number, topic = method.split("\t")
        assert number == f"{index:02d}"
        note = (_HERE / f"{number}.md").read_text()
        heading, block = note.split("```python\n")
        source, _ = block.split("```")
        assert heading.startswith("# ") and "assert " in source
        assert "denseon" in note.lower() and "graphify" in note.lower()
        print(number, topic, flush=True)
        subprocess.run(
            [sys.executable, "-I", "-B", "-"],
            cwd=_HERE.parent,
            input=source,
            text=True,
            check=True,
        )


if __name__ == "__main__":
    _replay()
