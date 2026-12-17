from hashlib import shake_256,sha256
from math import comb
from pathlib import Path
import sys

def colex(rank,n,k):
    js=[]
    while k:
        j=max(i for i in range(k-1,n) if comb(i,k)<=rank)
        rank-=comb(j,k)
        js.append(j)
        k-=1
        n=j
    assert rank==0
    return set(js)

def challenges(seed):
    result=bytearray()
    for level,m in enumerate([1024,110,30]):
        n=64 if not level else 128
        a=31
        b=0 if level else 10
        na=comb(n,a)
        bits=(na*comb(n-a,b)).bit_length()-1+a+b
        label=b'fp32-n30/ideal-mask/test/'+str(seed).encode('ascii')+bytes([level])
        tape=int.from_bytes(shake_256(label).digest((bits*m+7)//8),'little')
        for _ in range(m):
            tape,v=divmod(tape,1<<bits)
            rank,s=divmod(v,1<<(a+b))
            rb,ra=divmod(rank,na)
            ones=colex(ra,n,a)
            rest=sorted(set(range(n))-ones)
            twos={rest[i] for i in colex(rb,n-a,b)}
            for i in range(n):
                v=(i in ones)+2*(i in twos)
                if v:
                    v*=1-2*(s%2)
                    s//=2
                result.append(v%256)
            assert s==0
    return bytes(result)

if __name__=='__main__':
    raw=challenges(int(sys.argv[1]))
    Path(sys.argv[2]).write_bytes(raw)
    print("masks",sha256(raw).hexdigest())
