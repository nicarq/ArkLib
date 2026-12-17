import csv
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

from joint import ROOT,charges,ceildiv
from six import certificate,choose
from combine import DEN,GRID,PRICE,digest,fixed_energy,inverse,opening_inputs,read,select

ADVANCED={"dense","scatter6","scatter56","constant","alternating","field"}

@lru_cache(None)
def menu(u,t):
    if t==7520:
        ratios=(1,2,3,4,5,6,8,10,12,14,16,20,24,32)
        cuts=range(2750,7001,250)
    elif t:
        ratios=(4,8,12,16,20,24,32,48,64,96)
        cuts=range(1500,7001,500)
    else:
        ratios=(1,)
        cuts=range(2500,14001,500)
    result=[]
    start=u//50
    for k in ratios:
        cost=inverse(t,k)
        for cut in cuts:
            threshold=start+cut//50
            if threshold>=len(PRICE):
                continue
            fixed=PRICE[threshold][1]
            slope=max(((v-fixed)*cost[j-start-1] for j,(_,v) in enumerate(
                PRICE[threshold+1:],threshold+1)),default=0)
            result.append((fixed,slope,k,cut))
    return result

def evaluate(values,traces,par,ref,harm):
    rows,base,opening=values
    assert all((t+7)//8==row[2] for (_,t,_),row in zip(traces,rows))
    choices=[]
    for j in range(512):
        i,l,h=[171*(j-d)%512 for d in range(3)]
        c,n=opening[j] if j<240 else (0,0)
        options=charges(base[j]+c,n,rows[i],rows[l],rows[h],traces[l],traces[h],
                        par[i] if par else None,harm[l] if harm else None,ref[l][2] if ref else 0)
        group=[]
        for tag,u,t,v,w in options:
            u=ceildiv(u,50)*50
            for fixed,slope,k,cut in menu(u,t):
                fee=ceildiv(slope*(DEN*v+k*w),GRID)
                group.append((fixed,fee,tag,u,t,k,cut,slope,v,w))
        assert group
        choices.append(group)
    a,b,p,policy=select(choices)
    total=min(F(1),F(200,199)*p+F(199,200)**4096)
    return a,b,ceildiv(10**6*total.numerator,total.denominator),policy,[choose(g) for g in choices]

def report():
    with (ROOT/"shifts/hashes.tsv").open() as f:
        cases=list(csv.DictReader(f,delimiter="\t"))
    with (ROOT/"powers/results.tsv").open() as f:
        prior={r["case"]:r for r in csv.DictReader(f,delimiter="\t")}
    with (ROOT/"residue/results.tsv").open() as f:
        moments={r["case"]:r["moments_sha256"] for r in csv.DictReader(f,delimiter="\t")
                 if r["point"]=="averaged"}
    print("case\tprevious_ppm\tselected_ppm\tfixed\tpenalty\tcap\traw\tjoint\tsplit\tshift\ttrace_sha256\tharmonic_sha256\tpolicy_sha256")
    local_rows=[]
    for rec in cases:
        name=rec["case"]
        prev=prior[name]
        assert digest(name+".source")==rec["source"] and digest(name+".bin")==rec["witness"]
        assert digest(name+".bounds")==moments[name]
        raw=Path(name+".source").read_bytes()
        witness=Path(name+".bin").read_bytes()
        values=read(name+".bounds"),fixed_energy(witness,True),opening_inputs(name,raw,rec)
        par=ref=harm=None
        if name in ADVANCED:
            assert digest(name+".par")==prev["parity_sha256"]
            assert digest(name+".mid")==prev["spectral_sha256"]
            par,ref,harm=[read(name+x) for x in (".par",".mid",".harm")]
        a,b,p,policy,local=evaluate(values,read(name+".trace"),par,ref,harm)
        local_rows.append(certificate(name,local))
        with open(name+".choice","w") as f:
            for line in policy:
                print(*line,file=f)
        counts=Counter(x[2] for x in policy)
        print(name,prev["selected_ppm"],p,a,b,*(counts[t] for t in ("cap","raw","joint","split","shift")),
              digest(name+".trace"),digest(name+".harm") if harm else "-",digest(name+".choice"),
              sep="\t",flush=True)
    with open("six.tsv","w") as f:
        print("case\tfixed\tpenalty\tlocal_ppm\tdegree_six_ppm\tpolicy_sha256",file=f)
        for row in local_rows:
            print(*row,sep="\t",file=f)

if __name__=="__main__":
    report()
