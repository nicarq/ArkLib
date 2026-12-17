from long import *

def truncated(profile,table,k,bits_tail):
    product=GRID
    for n,c in profile:
        law=distribution(table,n,c)
        mass=sum(w for _,w in law)
        remaining=mass
        moment=0
        for v,w in law:
            moment+=w*factor(v,k)
            remaining-=w
            if remaining*2**bits_tail<=mass:
                break
        product=rounded(product*rounded(moment,mass),GRID)
    words=16*sum(n for n,c in profile)
    return F(Q,Q-99*words)*F(product,GRID)

def grouped(profile,table,k,bits_tail):
    product=F(15,16)**(16*k*32)
    for j in range(0,512,16):
        product*=truncated(profile[j:j+16],table,32*k,bits_tail)
    e=bits(min(F(1),product))//32
    return bits(min(F(1),F(1,2**e)+F(512,2**bits_tail)*F(1001,1000)))

def run_all():
    table=tuple(read_prices())
    groups=json.loads(Path("profiles.json").read_text())
    print("case\tb32\tb64\tb128\tb256\tb512")
    for name,case in groups.items():
        values=[grouped(case["columns"],table,k,96) for k in (32,64,128,256,512)]
        print(name,*values,sep="\t",flush=True)

if __name__=="__main__":
    run_all()
