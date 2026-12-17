import csv
import sys
from hashlib import sha256
from itertools import combinations
from pathlib import Path

from access import Q,I,images

ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/"reference"))
from minors import mul

def vectors(data,b,slots):
    first=[0]*128
    second=[0]*128
    for j in slots:
        offset=128*(1024*b+j)
        for k,v in enumerate(data[offset:offset+128]):
            first[k]+=v
            second[k]+=(j+1)*v
    return first,second

def project(x,s):
    return [(x[k]+s*x[k+64])%Q for k in range(64)]

def check(name):
    data=Path(name+".source").read_bytes()
    raw=memoryview(data).cast("b")
    rows=images(name)
    pairs=0
    count=0
    widths=[]
    for a,pivots in sorted(rows.items()):
        slots=sorted({(j//16)*16+k for j in pivots.values() for k in range(16)})
        assert len(slots)>=2 and 0<slots[1]-slots[0]<Q
        seen={b:vectors(raw,b,slots) for b in pivots}
        widths.append(len(seen))
        for s in (I,Q-I):
            proj={b:(project(x,s),project(y,s)) for b,(x,y) in seen.items()}
            assert all(any(x) or any(y) for x,y in proj.values())
            for b,c in combinations(seen,2):
                x,y=proj[b]
                z,w=proj[c]
                assert mul(x,w,s)!=mul(y,z,s),(name,a,b,c,s)
        pairs+=len(seen)*(len(seen)-1)//2
        count+=len(seen)
    return count,pairs,2*len(rows),max(widths)

def run():
    folder=Path(__file__).resolve().parent
    with (ROOT/"shifts/hashes.tsv").open() as f:
        sources={r["case"]:r["source"] for r in csv.DictReader(f,delimiter="\t")}
    with (folder/"results.tsv").open() as f:
        records=list(csv.DictReader(f,delimiter="\t"))
    print("case\timages\tpairs\tresidual_slots\tresidual_words\tmax_images_one_row")
    for r in records:
        name=r["case"]
        assert sha256(Path(name+".source").read_bytes()).hexdigest()==sources[name]
        assert sha256(Path(name+".free").read_bytes()).hexdigest()==r["free_sha256"]
        n,p,d,w=check(name)
        assert (n,p)==(int(r["images"]),int(r["minors"]))
        print(name,n,p,d,128*d,w,sep="\t",flush=True)

if __name__=="__main__":
    run()
