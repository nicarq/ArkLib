from os import environ
import sys
from pathlib import Path

ROOT = Path(environ["SRC"])
sys.path.insert(0, str(ROOT / "fourword/residual"))
sys.argv.append(environ["TARIFF"])
import envelope

envelope.constants()
_, values, _, _ = envelope.grids()
assert list(values) == list(map(int, Path("wide.txt").read_text().splitlines()))
print("Reference prices match every bin.")
