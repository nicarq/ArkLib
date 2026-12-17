from math import isqrt

S = 1<<320
COEFF = (24980,-28653,6376,-3054,1481,-957,508,-281)

def cosine_table():
    lo = hi = 0
    for _ in range(6):
        lo = isqrt(S*(S+lo)//2)
        hi = isqrt(S*(S+hi)//2)+1
    values = [(S,S),(lo,hi)]
    for _ in range(2,129):
        a,b = values[-1]
        left,right = values[-2]
        lower = 2*min(a*lo,a*hi)//S-right
        upper = -((-2*max(b*lo,b*hi))//S)-left
        values.append((lower,upper))
    for k,v in ((0,S),(64,0),(128,-S)):
        assert values[k][0]<=v<=values[k][1]
    assert max(b-a for a,b in values)<S//2**140
    return values

def lower(cos,x):
    total = 0
    for k,a in enumerate(COEFF):
        i = k*x%256
        lo,hi = cos[min(i,256-i)]
        total += min(a*lo,a*hi)
    return total

def digit(x):
    low = (x+8)%16-8
    return ((x-low)//16+8)%16-8

def certify():
    assert COEFF[1]+sum(map(abs,COEFF[2:]))<=0
    cos = cosine_table()
    gaps = []
    for x in range(256):
        assert digit(x)==((x+8)//16+8)%16-8
        target = 500*S*(digit(x)**2 + digit(-x)**2)
        gaps.append(lower(cos,x)-target)
    assert min(gaps)>0
    print("middle_milli",COEFF[0],"minimum_gap_micros",1000*min(gaps)//S)
    for k in range(2,len(COEFF)):
        for x in range(17):
            assert x <= k*x <= 128-x

if __name__=="__main__":
    certify()
