from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import re
import sys

from windows import HERE, Q, I

def sources():
    graph = json.loads((HERE / "graph.json").read_text())
    pdf = HERE.parent / "refs/akita.pdf"
    assert sha256(pdf.read_bytes()).hexdigest() == graph["source"]["pdf_sha256"]
    sys.path.insert(0, str(HERE.parent/"integrated"))
    from regenerate import instance, digest
    instance(0)
    entries = (HERE.parent / "moving/controls/aligned.root").read_text().splitlines()
    root = [(int(b),int(k)) for b,k,_ in map(str.split,entries)]
    Path("root").write_text("".join(f"{b} {k} {(-1)**(b+k)}\n" for b,k in root))
    reference = json.loads((HERE.parent / "reach/signed.json").read_text())
    for name in ("fixture", "root", "masks", "points"):
        assert digest(name) == reference[name]
    print("Recreated the four mixed-sign inputs and checked the pinned paper.")

def audit():
    names = []
    for path in sorted(HERE.glob("*.lean")):
        names.extend(re.findall(r"^theorem ([\w.]+)", path.read_text(), re.M))
    assert len(names) == len(set(names)) == 26
    assert {"freshLaw","pairComparison","leakageCost","momentComparison","prefixCost"} <= set(names)
    expected = [f"'AkitaPivots.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                for name in names]
    assert sorted(Path("Audit.out").read_text().splitlines()) == sorted(expected)
    print(f"Checked all {len(names)} local theorems against the standard axiom list.")

def rank(matrix):
    rows = [list(row) for row in matrix]
    count = 0
    for j in range(len(rows[0])):
        pivot = next((i for i in range(count,len(rows)) if rows[i][j] % Q), None)
        if pivot is None:
            continue
        rows[count], rows[pivot] = rows[pivot], rows[count]
        u = pow(rows[count][j], -1, Q)
        for i in range(count+1,len(rows)):
            a = u*rows[i][j] % Q
            if a:
                rows[i] = [(x-a*y) % Q for x,y in zip(rows[i],rows[count],strict=True)]
        count += 1
    return count

def projection():
    pairs = [[0]*128 for _ in range(128)]
    for k in range(16):
        for h in (0,64):
            pairs[k+h][4*k+h] = 1
        for j in (1,2,3):
            x,y = 4*k+j, 4*k+68-j
            plus,minus = k+16*j, k+128-16*j
            pairs[plus][x] = pairs[plus][y] = pairs[minus][y] = 1
            pairs[minus][x] = -1
    assert rank(pairs) == 128
    for s in (I,-I):
        projected = [[(a+s*b)%Q for a,b in zip(r,t,strict=True)]
                     for r,t in zip(pairs[:64],pairs[64:],strict=True)]
        assert rank(projected) == 64
        projected[-1] = projected[0]
        assert rank(projected) == 63
    print("Packing rank 128, both projections 64, repeated-row controls 63.")

def controls():
    target = Counter(((x+2*y)%5,y) for x,y in product(range(5),repeat=2))
    assert len(target) == 25 and set(target.values()) == {1}
    exposed = Counter(((x+2*y)%5,y) for x,y in product(range(5),repeat=2) if x==0)
    assert len(exposed) == 5
    for cut in range(1,5):
        hist = Counter((x+cut*y)%5 for x,y in product(range(4),repeat=2))
        assert max(hist.values()) <= 4
    print("Toy fibers 25 before extra exposure and 5 after it. Grid cap checked.")

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without optimization")
    audit()
    projection()
    controls()
    sources()
