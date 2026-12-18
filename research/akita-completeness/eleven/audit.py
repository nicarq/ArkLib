from ast import literal_eval
from pathlib import Path
from math import gcd
from geometry import partial_columns

Q=2**32-99
ROOT=Path(__file__).resolve().parent


class Space:
    def __init__(self,rows=()):
        self.basis={}
        self.extend(rows)

    def reduce(self,v):
        z=dict(v)
        while z:
            i=min(z)
            if i not in self.basis:
                break
            f=z[i]
            for k,u in self.basis[i].items():
                z[k]=(z.get(k,0)-u*f)%Q
                if not z[k]:
                    del z[k]
        return z

    def extend(self,rows):
        for v in rows:
            z=self.reduce(v)
            if z:
                i=min(z)
                a=pow(z[i],-1,Q)
                self.basis[i]={k:v*a%Q for k,v in z.items()}

    def extra(self,rows):
        copied=Space()
        copied.basis=self.basis.copy()
        copied.extend(rows)
        return len(copied.basis)-len(self.basis)


def addresses(a):
    j=[i for i in range(16,256) if i//64!=a or i%64<14 or i%64>52]
    t=[i for i in range(256) if i//64==a and 27<=i%64<=46]
    return j,t


def incidence(j,d,m):
    return {j%d:1,d+j%m:1}


def combined(a,d,m):
    j,t=addresses(a)
    return Space(incidence(x,d,m) for x in j).extra(incidence(x,d,m) for x in t)


def verify_trace(a,d,trace):
    j,t=addresses(a)
    assert combined(a,d,22)==0
    space=Space(incidence(x,d,176) for x in j)
    target=[incidence(x,d,176) for x in t]
    assert space.extra(target)==20
    for g,step,m,remaining in trace:
        assert 0<=g<16 and 22<=step<176 and step%22==0
        differences=[{d+x:1,d+(x+step)%176:Q-1} for x in range(g,176,16)]
        rank=space.extra(differences)
        total={k:v for row in differences for k,v in row.items()}
        assert len(total)==22
        zero_sum=space.extra([total])==0
        assert rank<=m<=3 and rank+int(zero_sum)<=3
        assert sum(bool(space.reduce(row)) for row in differences)<=3
        space.extend(differences)
        assert sum(bool(space.reduce({d+x:1,d+(x+22)%176:Q-1}))
                   for x in range(176))<=2*remaining
    assert space.extra(target)==0
    print("Verified linear restrictions",a,d,len(trace),"steps")


def check():
    raw=(ROOT/"geometry.log").read_text().splitlines()
    for a in (1,2):
        trace=literal_eval(next(r[r.index("["):] for r in raw
                                if r.startswith("Target,") and f") {a} [" in r))
        for d in (6,18,30):
            verify_trace(a,d,trace)
    for a in (0,3):
        for d in (6,18,30):
            assert combined(a,d,176)<=3
    for p in (1,2,4,8):
        for d in range(1,43):
            n=6*d
            if d%11==0 or n+11*p-gcd(n,11*p)>256:
                continue
            worst=max(combined(a,n,11*p) for a in range(4))
            expected=(d<=21 or d==23) if p<=4 else d<=12
            assert (worst==0)==expected
            assert (0<worst<=2)==(p==8 and d==13)
        ids=partial_columns(p)
        for r in range(60):
            strip=[(ids[(256*r+j)//6],(256*r+j)%6) for j in range(256)]
            candidates=[strip[(3 if p==8 else 0)+i*24] for i in range(11)]
            assert len(set(candidates))==1
            for a in range(4):
                j,t=addresses(a)
                for x in t:
                    sign=1 if a<2 else -1
                    terms=[(x,1),(x+132*sign,-1)] if p<8 else [
                        (x,1),(x+42*sign,-1),(x+88*sign,-1),(x+130*sign,1)]
                    assert all(i in j for i,v in terms[1:])
                    for terms_by in (strip,range(256)):
                        counts={}
                        for i,v in terms:
                            label=terms_by[i] if terms_by is strip else i%(11*p)
                            counts[label]=counts.get(label,0)+v
                        assert all(x==0 for x in counts.values())
    print("Verified period table and 19200 target corrections in native packet order.")


def selector(a,u,mask):
    rows=[]
    for x in addresses(a)[0]:
        v=incidence(x,30,22)
        for r in range(66,77):
            i,d=divmod(r*256+x-16768,11)
            if d==u and mask&(1<<(i%16)):
                v[52+r]=1
        rows.append(v)
    return len(Space(rows).basis)-50


def check_selectors():
    totals=[0]*4
    for line in (ROOT/"selectors.log").read_text().splitlines():
        a,d,n,word=map(int,line.split())
        totals[a]+=n
        assert word%257 and max(selector(a,u,word) for u in range(11))==d>=9
    assert totals==[65280]*4
    assert all(selector(1,u,0)==0 for u in range(11))
    print("Recomputed a representative of each rank bucket directly on the 63 columns.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check()
    check_selectors()
