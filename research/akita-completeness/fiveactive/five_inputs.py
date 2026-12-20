from os import chdir, environ
from pathlib import Path
from sys import argv, path

HERE = Path(__file__).resolve().parent
SRC = Path(environ.get("SRC", HERE.parent)).resolve()
path[:0] = [str(SRC / "fullcost"), str(SRC)]
argv[1:] = [str(Path(environ.get("TARIFF", HERE / "tariff.json")).resolve())]
chdir(SRC / "columnlaw" / "sparse")

from carriedcost import carried
from fullcost import price as full
from fullcost.price import quote, t

path[:0] = [str(SRC / s) for s in ("middlepartial", "mixedcost")]
from middlepartial.low_projection import pair

if not __debug__:
    raise RuntimeError("Use assertions.")

book = t.book

__all__ = ["SRC", "book", "carried", "full", "pair", "quote", "t"]
