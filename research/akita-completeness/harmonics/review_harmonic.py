import csv
from collections import Counter
from fractions import Fraction as F
from itertools import combinations,product
from pathlib import Path

from policies import ADVANCED
from joint import ROOT,harmonic,root4
from combine import read,GRID,DEN,LIMIT
from review import verify_curve

def check_policy(r,local=False):
    a=b=0
    lines=Path(r["case"]+(".local" if local else ".choice")).read_text().splitlines()
    assert len(lines)==512
    for line in lines:
        raw=line.split()
        tag=raw.pop(2)
        fixed,penalty,u,t,k,cut,slope,v,w=map(int,raw)
        assert tag in ("cap","raw","joint","shift","split")
        assert t=={"raw":18816,"shift":7520,"split":7520}.get(tag,0)
        assert fixed==verify_curve(u,t,k,cut,slope)
        assert v>=0 and w>=0 and penalty*GRID>=slope*(DEN*v+k*w)
        a+=fixed
        b+=penalty
    assert (a,b)==(int(r["fixed"]),int(r["penalty"])) and a<LIMIT
    cost=F(200*b,199*(LIMIT-a))+F(199,200)**4096
    if local:
        assert int(r["local_ppm"])-1<cost*10**6<=int(r["local_ppm"])
        upper=expanded(F(a,LIMIT),F(200*b,199*LIMIT))+F(199,200)**4096
        assert int(r["degree_six_ppm"])-1<upper*10**6<=int(r["degree_six_ppm"])<10000
        assert cost<=upper
    else:
        assert int(r["selected_ppm"])-1<cost*10**6<=int(r["selected_ppm"])
        assert int(r["selected_ppm"])<min(int(r["previous_ppm"]),10000)

def expanded(x,y):
    a=(437811265123600,-14574947037920000,168799088456000000,-832452560000000000,
       1984793000000000000,-2270000000000000000,1000000000000000000)
    b=(36564581418080000,51139528456000000,-117659560000000000,
       714793000000000000,-1270000000000000000,1000000000000000000)
    return (sum(c*x**k for k,c in enumerate(a))+y*sum(c*x**k for k,c in enumerate(b)))/37002392683203600

def check_expansion():
    from six import envelope
    for x in (F(0),F(79,1000),F(410,1000),F(646,1000),F(1),F(10001,10000),F(512)):
        for y in (F(0),F(7,1000),F(1)):
            price=expanded(x,y)
            assert price==envelope(x,y)
            assert price>=(min(1,y/(1-x)) if x<1 else 1)

def middle(name):
    bounds=[]
    for row in read(name+".harm"):
        r,l,p,minimum,res,m,c,one,two=row
        assert min(l,p,res,m,c,two)>=0 and two<=one
        assert 2*max(l,p)<=10**9*(2*448**2-832)
        v,q=harmonic(row)
        if minimum<0:
            assert q==683**2*448**4
        bounds.append(min(19040,root4(q)+root4(282*448**2*res)))
    print(name,"middle fourth-moment norm bounds",min(bounds),max(bounds))

def check_trace(name,r):
    data=memoryview(Path(name+".source").read_bytes()).cast("b")
    def row(cell,i):
        base=[(b*1024+r+512*cell)*128 for b in range(30)]
        return [data[start+(i-j)%128]*(1 if j<=i else -1) for start in base for j in range(128)]
    def dot(x,y):
        return sum(u*v for u,v in zip(x,y))
    cells=[[row(b,i) for i in range(128)] for b in range(2)]
    cross=[[[dot(x[0],z) for z in y] for y in cells] for x in cells]
    w=[2 if i%4 else 1 for i in range(256)]
    gram=[[cross[i//128][j//128][(j-i)%128]*(1 if i%128<=j%128 else -1)
           for j in range(256)] for i in range(256)]
    for i,j in ((23,124),(88,129),(176,110),(232,181),(255,255)):
        assert gram[i][j]==dot(cells[i//128][i%128],cells[j//128][j%128])
    weighted=[[x*y for x,y in zip(g,w)] for g in gram]
    t=sum(x*dot(a,b) for a,b,x in zip(weighted,gram,w))
    u=sum(x*y*dot(a,b)**2 for a,x in zip(weighted,w) for b,y in zip(gram,w))
    assert read(name+".trace")[r]==[r,t,u]

def check_phases(name,r):
    data=memoryview(Path(name+".source").read_bytes()).cast("b")
    def vector(b,i,offset):
        starts=[(h*1024+512*b+offset)*128 for h in range(30)]
        return [data[start+(i-j)%128]*(1 if j<=i else -1) for start in starts for j in range(128)]
    def retain(values):
        v=[sum(values[j::128]) for j in range(128)]
        return 190*min(sum((v+v)[i:i+126]) for i in range(128))+55*min(
            sum((v+v)[i:i+121]) for i in range(128))
    def square(z):
        return ((z+4)%8-4)**2
    disc=[]
    v=10**12
    for _ in range(40001):
        disc.append((v+999)//1000)
        v=-(-v*1000//1001)
    fees=list(map(int,(ROOT/"powers/fees.txt").read_text().splitlines()[0].split()))
    lc=(r+171)%512
    low=[vector(b,0,lc) for b in range(2)]
    active=sum(any(t%8 for x in low for t in x[128*i:128*(i+1)]) for i in range(30))
    one=min(retain([square(t*k) for t in x]) for k in range(1,8) for x in low)
    two=one
    lin=match=coherence=energy=0
    minimum=10**30
    w=[1 if i%4==0 else 2 for i in range(128)]
    for i,j,d in product(range(2),range(2),range(128)):
        x=vector(i,0,r)
        y=vector(j,d,r)
        weight=sum(u*v for u,v in zip(w,w[d:]+w[:d]))//2
        diag=i==j and d==0
        if diag:
            energy=max(energy,245*sum(t*t for t in x))
        else:
            hist=Counter((a%8,b%8) for a,b in zip(low[i],vector(j,d,lc)))
            two=min(two,max(0,245*min(sum(n*square(a*k+b*l) for (a,b),n in hist.items())
                         for k,l in product(range(1,8),repeat=2))-16*765*active))
        for sign in ((1,) if diag else (1,-1)):
            z=[a+sign*b for a,b in zip(x,y)]
            lin+=weight*disc[min(40000,retain([fees[abs(t)] for t in z])//100000)]
            xy=[sign*a*b for a,b in zip(x,y)]
            value=retain([301000*(t*t+4*c)-120*t**4 for t,c in zip(z,xy)])
            minimum=min(minimum,value)
            match+=weight*disc[min(40000,max(0,value//10**9))]
            if not diag:
                coherence=max(coherence,-retain([-a for a in xy]))
    row=read(name+".harm")[r]
    assert row[:4]==[r,lin,match,minimum] and row[5:]==[energy,coherence,256*one,256*two]

def cancellation():
    positions=range(4)
    matchings=(((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2)))
    for entries in product(list(product(positions,(-1,1))),repeat=4):
        cancel={(i,j) for i,j in combinations(positions,2)
                if entries[i][0]==entries[j][0] and entries[i][1]!=entries[j][1]}
        contains=[sum(edge in cancel for edge in m) for m in matchings]
        assert (max(contains)==0)==(not cancel)
        if max(contains)==1:
            assert any(x==1 for x in contains)
        if max(contains)==2:
            assert all(sum(s for k,s in entries if k==i)==0 for i in positions)
    assert sum((1 if i%4==0 else 2)**2 for i in range(256))==832

if __name__=="__main__":
    cancellation()
    with Path("results.tsv").open() as f:
        cases=list(csv.DictReader(f,delimiter="\t"))
    assert len({r["case"] for r in cases})==len(cases)==13
    for rec in cases:
        name=rec["case"]
        check_policy(rec)
        for (_,t,u),row in zip(read(name+".trace"),read(name+".bounds")):
            assert 0<=u<=t*t and row[2]==(t+7)//8
        if name in ADVANCED:
            middle(name)
    with Path("six.tsv").open() as f:
        local=list(csv.DictReader(f,delimiter="\t"))
    assert [r["case"] for r in cases]==[r["case"] for r in local]
    check_expansion()
    for rec in local:
        check_policy(rec,True)
    print("Checked both policies by rational tangents, all second traces and the degree-six expansion.")
    check_trace("field",447)
    check_trace("scatter6",13)
    print("Recomputed two fourth traces without rotation averaging.")

    check_phases("scatter6",0)
    print("Confirmed one complete ordered lag sum, coherence and low distance tables.")
