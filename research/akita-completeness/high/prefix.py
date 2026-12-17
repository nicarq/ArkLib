"""Replay the original 14-entry root with two modified groups of A2 addresses."""
import hashlib,json,sys
from pathlib import Path
from struct import iter_unpack
from math import comb
ROOT=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(ROOT/'independent'),str(ROOT/'selection'),str(ROOT/'extension')]
import audit
import occupied
from law import exposure_envelope
from bounds import CAP,SUFFIX,EP
from walk import digit
Q=2**32-99
D=Path(__file__).resolve().parent
PLAN=((7,752,2),(21,235,1))
FLAT=[-8]*7+[-7]
def coins():
    c=audit.read('reachability/coins.json')
    c['setup']={str(k*128):c['setup'][str(k*128)] for k in (341,651,36810)}
    x=sum(d*16**k for k,d in enumerate(FLAT))
    assert -Q//2<x<0
    for b,j,v in PLAN:
        for r in range(10):
            for t in range(128):
                if t%4==0 or t>=64:
                    addr=str(128*(r*1024+j)+t)
                    assert addr not in c['setup']
                    c['setup'][addr]=x*pow(v,-1,Q)%Q
    return c

def run(c):
    logs,known,raw,seen=audit.replay(c)
    assert len(raw)==5904*128
    rows=[tuple(x if x<128 else x-256 for x in raw[i:i+128]) for i in range(0,len(raw),128)]
    caps=[sum(exposure_envelope(rows[j::512]+[(0,)*128]*(12-len(rows[j::512])))) for j in range(512)]
    assert max(caps)<=495
    H=sum(224*((v+16)//32)**2 for v in caps)
    data=[x for x, in iter_unpack('<h',known)]
    z,e,t = [sum(x*x for x in data[a*128:b*128]) for a,b in [(0,1024),(1024,1108),(1108,1780)]]
    return rows,dict(main_digest=hashlib.sha256(known).hexdigest(),z=z,e=e,t=t,sha256=hashlib.sha256(raw).hexdigest(),log=logs.splitlines(),envelope=max(caps),high_cap=H)
def check():
    c=coins()
    rows,d=run(c)
    active=set(i for i,y in enumerate(rows) if any(y))
    occupied_sites={i%512 for i in active if i<3312}
    assert occupied_sites=={51,179,193,208,321,368}
    for b,_,_ in PLAN:
        start=3312+80*b
        for k in range(80):
            assert rows[start+k]==(FLAT[k%8],)*128
            active.remove(start+k)
    assert all(i<3072 for i in active) and len(active)==6
    assert all((i%512)!=0 for i,y in enumerate(rows) if any(y))
    assert d['envelope']<=310
    assert all(not (384<=j<464) for j in occupied_sites)
    assert {j for j in occupied_sites if 288<=j<368}=={321}
    d.update(first_row=7,second_row=9,clean=[79,80],raw_value=sum(v*16**k for k,v in enumerate(FLAT)))
    scalar=lambda z:(z-32*digit(z))**2+digit(z)**2
    maxima=[max(scalar(m*x) for x in range(-31,32,2)) for m in [8,7]]
    assert maxima==[128,250]
    assert max(scalar(z) for z in range(-279,280))==337
    total=224*(139*128+20*250+6*337)
    assert d['e']==0 and d['t']==14336 and total+d['t']+SUFFIX<CAP
    assert len(c['setup'])==1603
    d.update(joint_Z=total,exact_ceiling=total+d['t']+SUFFIX,
             pinned_scalars=len(c['setup']),setup_bits=30*len(c['setup']))
    return d

def dictionary():
    scalar=lambda z:(z-32*digit(z))**2+digit(z)**2
    pairs=max(scalar(z) for z in range(-496,496))
    one=max(scalar(m*x) for m in range(1,9) for x in range(-31,32,2))
    assert pairs<=2*one and one==250
    assert max(scalar(z) for z in range(-528,496))==512
    num=sum(comb(512,j)*4**j for j in range(93))+512*16**128+1
    assert num<2**548
    z=224*(2*92*one+6*512)
    t=8*1290000
    p=8*EP//12
    assert p==8*344960 and z+t+p+SUFFIX<CAP
    return dict(singles=one,pairs=pairs,row_bits=num.bit_length(),joint_Z=z,T=t,P=p,
                total=z+t+p+SUFFIX,margin=CAP-z-t-p-SUFFIX)

def report():
    out={}
    old=audit.read('selection/reached.json')
    for key,c in [('original',audit.read('reachability/coins.json')),('dependent',occupied.tape()[0])]:
        _,d=run(c)
        assert old[key]['digest']==d['sha256']
        out[key]=d
    out['flat']=check()
    out['dictionary']=dictionary()
    return out

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    print(json.dumps(report(),indent=1))
