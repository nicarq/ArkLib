import sys
from pathlib import Path

ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/"variance"))
from integrate import bound,control,digest,moments,opening_inputs,plans,read,table,up_sqrt

def group(u):
    return (414+u)%64

def layout():
    links=[(151,210),(161,220),(163,222)]
    links.extend((10*b+a,10*(b-1)+a-1) for b in range(25,29) for a in (1,3))
    edges=[tuple(sorted([8*group(u),8*group(v)])) for u,v in links]
    assert len({x for e in edges for x in e})==22
    cells=[{u for u in range(300) if group(u)==j//8} for j in range(512)]
    assert all(len(c) in (4,5) for c in cells)
    return cells,edges

def compute(name):
    def record(path):
        r,=[x for x in table(path) if x["case"]==name and x.get("point","averaged")=="averaged"]
        return r
    inputs=record("shifts/hashes.tsv")
    earlier=record("harmonics/results.tsv")
    powers=record("powers/results.tsv")
    assert digest(name+".source")==inputs["source"]
    assert digest(name+".bounds")==record("residue/results.tsv")["moments_sha256"]
    for path,tag,source in [(".harm","harmonic",earlier),(".trace","trace",earlier),
                            (".mid","spectral",powers),(".par","parity",powers)]:
        assert digest(name+path)==source[tag+"_sha256"]
    opening=opening_inputs(name,Path(name+".source").read_bytes(),inputs)
    columns,edges=layout()
    cap=[224 if 80<=j<272 else 0 for j in range(512)]
    choices=plans(*(read(name+ext) for ext in (".bounds",".trace",".par",".mid",".harm")),
                  cap,opening,columns)
    values=[]
    with open(name+".prices","w") as out:
        for j,choice in enumerate(choices):
            n=len(columns[j])
            print(j,n,*choice,file=out)
            values.append(moments(n,choice))
    assert len(values)==512
    a,b=(control(columns,edges,values,i) for i in (0,2))
    return (name,bound(a,b),*a,*b,up_sqrt(a[2]),up_sqrt(b[2]),a[1]+101*b[1],
            digest(name+".prices"))

if __name__=="__main__":
    print("case\tupper_ppm\ta_lo\ta_hi\tvar_a\tb_lo\tb_hi\tvar_b\tsd_a\tsd_b\tmean_charge\tprices_sha256")
    for name in ("field","constant","alternating"):
        print(*compute(name),sep="\t",flush=True)
