"""Upper joint tail by the weighted alias sums at four frequencies per block."""
from fold import coins,source,SIZE,F,TARGETS
from spectrum import sine,sqrt,pi1,angle
from selected import angular,count
import json

def trig(k):
    a,b=sine(k,256)
    return (-b,-a) if k%512>=256 else (a,b)

def radii(y):
    def modulus(k):
        def c(d):
            a=b=0
            for i,v in enumerate(y):
                assert v>=0
                l,r=trig(2*k*i+d)
                a+=v*l
                b+=v*r
            return max(abs(a),abs(b))
        return sqrt(c(128)**2+c(0)**2)
    H={j:modulus(j) for j in range(1,256,2)}
    p={j:(7*z*z+z*sum(H[(j+64*s)%256] for s in [1,2,3]))/4 for j,z in H.items()}
    assert all(p[j]==p[256-j] for j in p)
    rank=sorted(range(3,128,2),key=p.get,reverse=True)
    assert p[1]==max(p.values())
    return p[1],p[rank[0]],p[rank[1]]

def joint(law,l,r,h):
    j=len(law)
    x=y=0
    for i,n in enumerate(law):
        while j and 4906*l[i]+4970*r[j-1]>h:
            j-=1
            x+=law[j]
        y+=n*x
    return y

def costs(d,v,axes):
    a,b,c=d
    lo=1-(pi1/(2*axes))**2/2
    def energy(i):
        z=min(F(961),((2*i+31)/(2*128*lo))**2)
        return int((2*z*a+2*961*b+(3968-2*z-1922)*c)/128)
    return list(map(energy,range(len(v))))

def report():
    angle()
    rows,g,sha,_=source(coins())
    x,=[u for u,n in g.items() if n==70]
    y=[-v//8 for v in x]
    assert all(rows[7*512+288+i]==(((-8 if i%8<7 else -7),)*128) for i in range(80))
    ex=[]
    for i in range(512):
        ys=rows[i::512]
        if any(any(z) for k,z in enumerate(ys) if k not in (7,9)):
            ex.append(sum(sum(sorted(map(abs,z),reverse=True)[:31]) for z in ys))
    assert sorted(ex)==[31,31,31,62,62,279]
    delta=224*sum(i*i for i in ex)
    assert delta==19804288
    a,b=radii([1]*128),radii(y)
    axes=16
    c,old=angular(n=axes)
    law=count(c)
    l=[min(old(i),u) for i,u in enumerate(costs(a,law,axes))]
    r=costs(b,law,axes)
    assert sorted(l)==l and sorted(r)==r
    bounds=[]
    for t in TARGETS:
        union=joint(law,l,r,t-delta)*axes**2
        keep=union-96*SIZE
        assert keep>0
        den=SIZE*(SIZE-96)
        power=den.bit_length()-keep.bit_length()
        while keep<<power>=den:power-=1
        assert keep<<power<den<=keep<<(power+1)
        bounds.append(dict(raw=t,union=union,upper_power=power))
    return dict(source=sha,spectral_ceilings=[[int(k)+1 for k in d] for d in (a,b)],
                others=delta,events=bounds)
if __name__=='__main__':print(json.dumps(report(),indent=1))
