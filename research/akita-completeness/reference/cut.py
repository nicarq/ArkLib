from long import *

def floor_power(v,k):
    u=GRID+int(v*GRID/15)
    while k>1:
        assert k%2==0
        u=(u*u)//GRID
        k//=2
    return u

def above(profile,k=2**18):
    assert len(profile)==512 and sum(n for n,c in profile)==164*8
    table=read_prices()
    prod=GRID
    for n,c in profile:
        law=distribution(table,n,c)
        mass=sum(w for _,w in law)
        tail=mass
        moment=0
        for v,w in law:
            moment+=w*factor(v,k//16)
            tail-=w
            if tail*2**42<=mass:
                break
        prod=rounded(prod*rounded(moment,mass),GRID)
    upper=F(prod,floor_power(F(19,1000),k))
    return F(1,2**33)+upper

if __name__=="__main__":
    raw=json.loads(Path("price-profile.json").read_text())
    print(bits(min(F(1),above(raw))))
