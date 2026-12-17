"""Exploration only. Exact evaluation in eight.py."""
from eight import *
sys.path.insert(0,str(Path(m.__file__).parent))
from choose import L,raw,ln2,log,add,scan
def choice(h,mode,e,b,cap,groups=0,extra=0):
    x,y,w=WEIGHTS[h]
    strong,weak=m.SHAPES[h]
    basis=9805824+72*BASE+(5-strong-weak-int(mode>0))*(MAX-BASE)
    basis-=extra*(MAX-BASE)
    def point(i):
        d=100-y//4
        a=d-x
        t=a*i/1e8
        j=ceil(F(i*a,d))
        u=t*100/x
        s=t*100/w
        ans=256*(a*scan.mgf(b,i)+d*scan.mgf(b,j))/100+x/100*(raw(u)+16*L(u))+4*L(t)
        ans+=w/100*(strong*(16*log(9/8)+L(2*s)/2)+weak*(16*log(3/2)+L(8*s)/8))
        ans+=w/100*({0:0,1:8*log(257/256)+L(4*s)/4,8:8*log(65/64)+L(16*s)/16}[mode])
        ans+=w/100*extra*(8*log(9/8)+L(16*s)/16)
        ans+=y/100*(32*log(513/512)+L(100*t/y))
        worst=2*t*(MAX-BASE)
        partial=add(L(32*t)/16+add(0,(e-41)*ln2),worst+(e-90)*ln2)
        ans+=min(worst,partial) if h!=2 else min(worst,add(L(64*t)/32,worst-90*ln2))
        if groups:ans+=36*L(groups*t)/groups
        return (round((t*(cap-basis)-ans)/ln2,2),i)
    return max(point(i) for i in range(34,226,3))
if __name__=='__main__':
    for h,mode,e,extra in [(4,1,0,0),(4,8,53,0),(4,0,111,0),(3,8,60,1),(3,0,111,1),(3,0,154,0),(1,0,122,1),(1,0,154,0),(2,0,123,0)]:
        print(h,mode,e,extra)
        for cap in (19750000,19800000,19850000):
            choices=[choice(h,mode,e,b,cap,extra=extra) for b in r.grid]
            a=[(round(s*.9166+e+scan.mass(b)-14,1),b,i) for b,(s,i) in zip(r.grid,choices)]
            print(cap,sorted(a)[:2])
