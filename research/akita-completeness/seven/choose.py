from six import *
sys.path.insert(0,str(ROOT/"trio"))
from explore import log,exp,ln2,M,add
import scan
@lru_cache(None)
def L(s):
    return M(1,s)+sum(k*log(sum(exp(s*w*(x*x-1.5)) for x in [0,1,1,2])/4) for w,k in [(1,32),(2,96)])
@lru_cache(None)
def raw(t):
    R=459648
    def clipped(k,d,g):
        y=t*R
        e= y if y<=k else log(k+1)+k*log(y)-__import__('math').lgamma(k+1)
        return add(add(2*L(t),2*L(-t)),add(e-d*ln2,g*t-205*ln2))
    return 28*L(t)+4*clipped(102,414,142000)+4*clipped(156,560,108000)
def study(h,mode,b,cap,res):
    strong,weak=SHAPES[h]
    basis=9805824+54*115248+(5-strong-weak-int(mode>0))*(344960-115248)
    def point(i,x,y):
        w=100-4*x-y
        d=1-y/400
        a=d-x/100
        t=a*i/10**6
        j=ceil(F(i*(400-y-4*x),400-y))
        s=t*100/w
        ans=256*(a*scan.mgf(b,i)+d*scan.mgf(b,j))+x/100*raw(t*100/x)+4*L(t)
        ans+=w/100*(strong*(16*log(9/8)+L(2*s)/2)+weak*(16*log(3/2)+L(8*s)/8))
        ans+=w/100*({0:0,1:8*log(257/256)+L(4*s)/4,8:8*log(65/64)+L(16*s)/16}[mode])
        ans+=y/100*(32*log(513/512)+L(100*t/y))
        if res:ans+=54*L(t*res)/res
        return (round((t*(cap-basis)-ans)/ln2,2),i,x,y)
    return max(point(i,x,y) for x in range(16,23) for y in (4,8) if 4*x+y<=92 for i in range(88,224,2))
if __name__=='__main__':
    for h,mode in [(4,1),(3,8),(2,0),(1,0)]:
        for cap,res in [(17470000,0),(24950000-1200000-49152-54*115248,1)]:
            print(h,mode,cap,[study(h,mode,b,cap,res) for b in (16,52,-8)])
