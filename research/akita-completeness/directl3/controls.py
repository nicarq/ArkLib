from direct import UNIT, CAP, F, Path, penalty, read_prices
from itertools import product


def decay():
    values=[]
    x=1000*UNIT
    for _ in range(40001):
        values.append((x+999)//1000)
        x=(x*1000+1000)//1001
    return values


UPPER=decay()
ROOT=Path(__file__).resolve().parents[1]
FEES=list(map(int,(ROOT/"powers/fees.txt").read_text().splitlines()[0].split()))
PERIOD=128


def costs(left,right,sign):
    fee=[0]*PERIOD
    loss=[0]*PERIOD
    for index,(u,v) in enumerate(zip(left,right,strict=True)):
        v*=sign
        k=index%PERIOD
        s=u+v
        fee[k]+=FEES[abs(2*s)]
        loss[k]+=400000*(u*u+v*v+6*u*v)-1000*s**4
    return fee,loss


def lower(values):
    terms=values+values
    def retained(n):
        return sum(values)-max(sum(terms[i:i+n]) for i in range(PERIOD))
    return 190*retained(2)+55*retained(7)


def actual(values):
    return 245*sum(values[:121])+190*sum(values[121:126])


def recheck(name,r):
    data=memoryview(Path(name+".source").read_bytes()).cast('b')
    def vector(i,d):
        row=[]
        for block in range(30):
            pos=(block*1024+r+512*i)*PERIOD
            cell=data[pos:pos+PERIOD]
            row.extend(reversed(cell[:d+1]))
            row.extend(-x for x in reversed(cell[d+1:]))
        return row
    pairs=matches=0
    minimum=None
    for i,j in product(range(2),repeat=2):
        left=vector(i,0)
        for d in range(PERIOD):
            right=vector(j,d)
            wt=sum((1+(k%4!=0))*(1+((k+d)%4!=0)) for k in range(PERIOD))
            for sign in (-1,1):
                if i==j and d==0 and sign<0:
                    continue
                fee,loss=costs(left,right,sign)
                f,v=lower(fee),lower(loss)
                minimum=v if minimum is None else min(minimum,v)
                assert min(f,v)>=0
                pairs+=wt*UPPER[min(40000,f//100000)]
                matches+=wt*UPPER[min(40000,v//UNIT)]
    record=Path(name+".second").read_text().splitlines()[r]
    assert [2*i for i in map(int,record.split())]==[2*r,pairs,matches,2*minimum]
    for i,j,d in ((0,1,17),(1,1,64),(1,0,127)):
        for sign in (-1,1):
            fee,loss=costs(vector(i,0),vector(j,d),sign)
            f,v=lower(fee),lower(loss)
            for offset in range(128):
                rel=sign if d+offset<128 else -sign
                x,y=costs(vector(i,offset),vector(j,(d+offset)%128),rel)
                assert f<=actual(x) and v<=actual(y)
    print(name,r,"1022 signed ordered lag cases and 768 translated comparisons")


def scalar():
    prices=read_prices()
    for k in range(2,15):
        for g in (0,1,50,4100,4710,4711,9000,34567,142500):
            p=penalty(k,g)
            assert all(p<=UNIT*z*z+k*(g-z)**4 for z in range(min(g,CAP)+1))
    assert prices[(45808+49)//50]<49*10**7
    for q in (F(0),F(399,640),F(49,50),F(995,1000),F(1)):
        a=F(399,640)
        assert (1-a)*(q**4096-a**4096)<=max(0,q-a)
    for n in range(1,8):
        for cutoff in range(1,9):
            a=F(cutoff,8)
            for counts in product(range(4),repeat=3):
                prices=[F(x,2) for x in counts]
                q=min(1,sum(prices)/3)
                assert 3*(1-a)*(q**n-a**n)<=sum(max(0,x-a) for x in prices)
    print("117 discrete penalty comparisons, five retry boundaries, 3584 small price triples")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    scalar()
    for label,r in (("constant",0),("two",171),("field",511)):
        recheck(label,r)
