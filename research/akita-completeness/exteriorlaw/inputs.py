"""Reconstruct the deterministic inputs before the fresh mask vector and common point."""
import json
from pathlib import Path
from runpy import run_path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"slices"))
prior = run_path(str(ROOT/"slices/examples.py"))
checked_cells, bounds = prior["checked_cells"], prior["bounds"]


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    print(json.dumps({n:[checked_cells(n),list(bounds(n))]
                      for n in ("separate","two","repeat","constant","alternating","field")}))
