import os
import sys
from hashlib import sha256
from pathlib import Path

from observations import SRC


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def dependencies():
    known = {
        Path(module.__file__).resolve()
        for module in tuple(sys.modules.values())
        if getattr(module, "__file__", None)
        and Path(module.__file__).resolve().is_relative_to(SRC)
    }
    known.update(
        [
            SRC / "pooledcost" / "Statement.lean",
            SRC / "pooledcost" / "separate" / "offers.log",
            SRC / "pooledcost" / "separate" / "curve.txt",
        ]
    )
    pinned = {
        SRC / line.split()[0]
        for line in Path("dependencies.log").read_text().splitlines()[1:]
    }
    assert known <= pinned, known - pinned
    assert (
        digest(SRC / "pooledcost" / "Statement.lean")
        == "0da1e9c570275d54f19a5f0abcb4e2fd7933ac2f49b7409eee527780c66e59b0"
    )
    print("prices.json", digest(Path(os.environ["TARIFF"])))
    for file in sorted(pinned):
        print(file.relative_to(SRC), digest(file))


if __name__ == "__main__":
    dependencies()
