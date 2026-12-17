from pathlib import Path

Q=2**32-99
I=983270775

def mul(a,b,i):
    u=int.from_bytes(b"".join(x.to_bytes(9,"little") for x in a),"little")
    v=int.from_bytes(b"".join(x.to_bytes(9,"little") for x in b),"little")
    product=(u*v).to_bytes(9*128,"little")
    c=[int.from_bytes(product[j:j+9],"little") for j in range(0,len(product),9)]
    return [(x+i*y)%Q for x,y in zip(c[:64],c[64:],strict=True)]

def check(rows,i):
    for j in range(len(rows)):
        pivot=next((k for k in range(j,len(rows)) if any(rows[k][j])),None)
        if pivot is None:
            return False
        rows[pivot],rows[j]=rows[j],rows[pivot]
        a=rows[j][j]
        for k in range(j+1,len(rows)):
            b=rows[k][j]
            if any(b):
                for l in range(j+1,len(rows)):
                    rows[k][l]=[(x-y)%Q for x,y in zip(mul(a,rows[k][l],i),mul(b,rows[j][l],i),strict=True)]
                rows[k][j]=[0]*64
    return True

def verify():
    assert 64*(Q-1)**2<2**72 and I*I%Q==Q-1
    assert pow(Q,64,256)==1 and pow(Q,32,256)!=1
    for name in ["constant","alternating","field"]:
        chosen=[list(map(int,s.split())) for s in Path(name+".rank").read_text().splitlines()]
        assert chosen==[[(37*j)%1024 for j in range(30)]]*2
        v=memoryview(Path(name+".minors").read_bytes()).cast("b")
        assert len(v)==2*30*30*128 and max(map(abs,v))<=16
        zero=[0]*64
        one=[1]+[0]*63
        for index,i in enumerate((I,Q-I)):
            def entry(r,c):
                a=((index*30+r)*30+c)*128
                return [(v[a+k]+i*v[a+64+k])%Q for k in range(64)]
            rows=[[entry(r,c) for c in range(30)] for r in range(30)]
            assert check(rows,i)
            assert not check([[one,zero],[one,zero]],i)
            assert not check([[one,one],[one,one]],i)
        print(name,"both projected minors have rank 30")

if __name__=="__main__":
    verify()
