from hashlib import sha256
from pathlib import Path
import csv

ROOT = Path(__file__).resolve().parents[1]
with (ROOT/"shifts/hashes.tsv").open() as f:
    expected = {r["case"]: r for r in csv.DictReader(f, delimiter="\t")}
assert len(expected) == 13
print("case\tenergy\tpeak\tfree rows checked")
for name, row in sorted(expected.items()):
    w = Path(name+".bin").read_bytes()
    assert len(w) == 12*512*128
    assert sha256(w).hexdigest() == row["witness"]
    v = memoryview(w).cast("b")
    cells = [sum(x*x for x in v[i*128:(i+1)*128]) for i in range(3312+80*15, 3312+80*16)]
    assert max(cells) <= 7616
    sparse, active = map(int, Path(name+".check").read_text().split())
    assert bool(sparse) == (name in ("scatterRankOne", "scatterEdge"))
    assert active == sparse*10
    print(name, sum(cells), max(cells), active if sparse else "-", sep="\t")
