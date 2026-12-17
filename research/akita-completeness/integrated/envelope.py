from pathlib import Path
import json
import sys

from prices import R_FINE, cut_passes, fixed_part, levels, minimum_milli, price_product
from regenerate import records, score
from energy import tail_table

counts = (16,80,152,128,136)
root = Path(__file__).resolve().parent

def groups(src):
    grouped = [[] for _ in counts]
    for j,col in enumerate(src["columns"]):
        n,fixed = fixed_part(j,col)
        grouped[n].append(fixed)
    if tuple(map(len, grouped)) != counts:
        raise ValueError("Unexpected fresh vector counts")
    return [sorted(g) for g in grouped]

def fits(src, limits):
    return all(x <= y for row,ceilings in zip(groups(src),limits,strict=True)
               for x,y in zip(row,ceilings,strict=True))

def reference(tails):
    samples = [groups(score(i,r)) for i,r in enumerate(records())]
    assert len(samples) == 5
    limits = [[64*((max(items)+63)//64) for items in zip(*rows,strict=True)]
              for rows in zip(*samples,strict=True)]
    steps = [levels(n,x,tails) for n,row in enumerate(limits) for x in row]
    assert len(steps) == 512
    product = price_product(steps,40)
    assert cut_passes(product,40,R_FINE) and minimum_milli(product,40) == 19
    return limits

if __name__ == "__main__":
    limits = reference(tail_table(Path(sys.argv[1])))
    if len(sys.argv) == 2:
        print(json.dumps(limits))
    else:
        assert limits == json.loads((root/"limits.json").read_text())
        match = fits(json.loads(Path(sys.argv[2]).read_text()), limits)
        print("Fits the fixed-energy limits." if match else "Outside the fixed-energy limits.")
        sys.exit(0 if match else 1)
