from fractions import Fraction as Q
from math import ceil, comb
from pathlib import Path
import json, sys
from os import environ

root = Path(environ["SRC"])
tariff = Path(environ["TARIFF"])
sys.path.insert(0, str(root / "pooledcost" / "coupled"))
import quote as pq
import curves as cv
from curves import MASS, LINE, up, BITS, COPIES, S, combine, centered, envelope
from transfer import GAP, DEBIT, SELECT
from functools import lru_cache, cache
from collections import Counter


@cache
def quotes():
    return pq.tariffs(tariff)


def low(n):
    assert n in (-1, -3)
    return ((0, 14336),) if n == -1 else centered(4820, 14336, 425)


def cost(x, slope):
    return float(Q(1000, 199) / GAP * (S - DEBIT * (S - x) / slope))
