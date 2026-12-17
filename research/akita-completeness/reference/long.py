from report import *

GRID=2**96

def rounded(n,d):
    return (n+d-1)//d

@lru_cache(None)
def factor(v,k):
    assert 0<=v<=SCALE and k>0 and not k&(k-1)
    u=GRID+rounded(v*GRID,15*SCALE)
    for _ in range((16*k).bit_length()-1):
        u=rounded(u*u,GRID)
    return u

def numerator(profile,table,k):
    count=sum(n for n,_ in profile)
    assert count%8==0
    prod=GRID
    for n,c in profile:
        law=distribution(table,n,c)
        term=rounded(sum(w*factor(v,k) for v,w in law),sum(w for v,w in law))
        prod=rounded(prod*term,GRID)
    return F(Q,Q-99*16*count)*F(prod,GRID)

def product(profile,table,k):
    return min(F(1),numerator(profile,table,k)*F(15,16)**(16*k))

def run():
    table=tuple(read_prices())
    groups=json.loads(Path("profiles.json").read_text())
    print("case\timages\tsource\tb128\tb256\tb512\tb1024\tb2048\tb4096")
    for name,case in groups.items():
        if "joint" in case:
            group=case["joint"]
            law="windows"
        elif Path(name+".rank").exists():
            ranks=[list(map(int,row.split())) for row in Path(name+".rank").read_text().splitlines()]
            assert len(ranks)==2 and all(len(set(r))==30 for r in ranks)
            group=case["columns"]
            assert sum(n for n,c in group)==8*180
            law="minors"
        else:
            continue
        values=[bits(product(group,table,k)) for k in (128,256,512,1024,2048,4096)]
        print(name,sum(n for n,c in group)//8,law,*values,sep="\t",flush=True)

if __name__=="__main__":
    run()
