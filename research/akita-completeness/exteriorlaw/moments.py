"""Outer second norms of fresh L2 fourth moments for the specified input classes."""
from collections import defaultdict
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"pairedlaw"))
from charge import complete_column, placement
from mask_cross import complete, joint


def report():
    data = defaultdict(list)
    for j in range(512):
        ordinary = j<240 and not 96<=j<120
        pos = placement(j)
        for k in (0,7):
            data[f"local-{k}",ordinary].append(complete_column(k,k,*pos,ordinary))
        for a,b in ((3,11),(3,3),(7,11)):
            data[f"periodic-{a}-{b}",ordinary].append(complete(joint(a,b,*pos),ordinary))
    print("family projected columns minimum maximum")
    for (family,ordinary),row in sorted(data.items()):
        assert len(row)==(216 if ordinary else 296)
        print(family,ordinary,len(row),min(row),max(row))
        assert max(row) <= (190 if family=="local-0" else 12)*10**12


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    report()
