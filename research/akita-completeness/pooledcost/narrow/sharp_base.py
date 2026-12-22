from pathlib import Path
import os
import sys

here = Path(__file__).resolve().parent
tariff_path = Path(os.environ["TARIFF"])
root = Path(os.environ["R"])
side = root / "pooledcost" / "coupled"
sys.path.insert(0, str(side))
import quote
import curves
from transfer import SELECT, SLOPE, S, DEBIT, GAP


def previous_bounds():
    charges = quote.charges(*quote.tariffs(tariff_path))
    floor, top = [], []
    for (_, size, _, _, _), hist in curves.layouts():
        if size >= 2:
            top.append(sum(n * charges[k][0] for k, n in hist.items()))
            floor.append(sum(n * charges[k][1] for k, n in hist.items()))
    print("multiple residues, floor, upper", len(floor), min(floor), max(top))
    assert min(floor) >= -7813954196 and max(top) == 153524357395


if __name__ == "__main__":
    previous_bounds()
