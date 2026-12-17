"""Deterministic upper energy for the reconstructed prefix across every admitted L3 mask."""
from fold import coins,source,p,r,SIZE,ROOT,F
from struct import iter_unpack
from collections import Counter
from importlib.util import spec_from_file_location,module_from_spec
import json
def replay(c):
    spec=spec_from_file_location('separate_replay',ROOT/'reachability'/'check.py')
    m=module_from_spec(spec)
    spec.loader.exec_module(m)
    return m.replay(c)
def cost(z):
    a,b=r.split(z)
    assert -16<=a<=15 and -16<=b<=15 and z==a+32*b
    return a*a+b*b

def report():
    c=coins()
    assert len(c['setup'])==1913
    rows,g,sha,digest=source(c)
    data,independent=replay(c)
    assert digest==independent['digest']
    _,main,_,_=p.audit.replay(c)
    assert [x for x, in iter_unpack('<h',main)]==[x for y in data for x in y]
    t=sum(x*x for a in data[1108:1780] for x in a)
    assert t==14336 and not any(any(y) for y in data[1024:1108])
    active={i//512 for i,v in enumerate(rows) if any(v)}
    assert active=={0,1,2,3,4,5,7,9}
    counts=Counter()
    other=[]
    for j in range(512):
        ys=[(i,v) for i,v in enumerate(rows[j::512]) if any(v)]
        if not ys:continue
        if len(ys)==1 and ys[0][0]==7:
            assert min(ys[0][1])==max(ys[0][1])
            counts[ys[0][1][0]]+=1
        elif len(ys)==1 and ys[0][0]==9:assert 384<=j<464
        else:other.append(sum(sum(sorted(map(abs,v),reverse=True)[:31]) for _,v in ys))
    assert counts=={-8:69,-7:10} and sorted(other)==[31,31,31,62,62,279]
    f=max(69*cost(-8*j)+10*cost(-7*j) for j in range(-31,32,2))
    h=max(70*cost(-8*j)+10*cost(-7*j) for j in range(-61,63))
    g=sum(max(cost(j) for j in range(-n,n+1)) for n in other)
    planes=224*(f+h+g)
    partial=len(active)*344960
    cap=planes+t+partial+49152
    low=224*(69*64+(10+80+6)*256)
    assert cap==13805888 and cap<24200000
    assert (1100000000-low-1024*915000)**2>4*low*1024*915000
    assert 1100000000>low+1024*915000
    from math import ceil
    ratio=F(10213,10000)
    constant=7*57344+256
    a=((ratio**32+ratio**-32)/2-1)/(32**2*8*128)
    err=128*(ratio**-2016+ratio**-2081)*F(25,12)**8*(256+F(cap,constant)*((1+a*constant)**248-1))
    err=F(ceil(err*10**8),10**8)
    pass_ppm=int(10**6*(1-F(3102821*cap,100000*776026197)-err)*(1-F(1,2**79)))
    fail=F(10**6-pass_ppm,10**6)**4096
    bits=fail.denominator.bit_length()-fail.numerator.bit_length()-1
    while fail>=F(1,2**(bits+1)):bits-=1
    assert bits>=3400 and fail<F(1,2**(bits+1))
    assert (F(96,SIZE)**4)**8<F(1,2**(bits+1))
    return dict(source=sha,independent=independent,active=sorted(active),
                planes=[f,h,g],low=low,both_planes=planes,
                images=t,partials=partial,binary=49152,full=cap,pass_ppm=pass_ppm,exhaustion_bits=bits)
if __name__=='__main__':print(json.dumps(report(),indent=1))
