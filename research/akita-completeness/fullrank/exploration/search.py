from pricing import *
from math import log
def ln(z):return (log(z.numerator)-log(z.denominator))
def case(n,a,e,b,i,y,w,lost=False):
    tau=F(i,10**6)
    z,base=attached(n,i,y)
    v,delta,slope=response(b,i,y)
    if slope>Q:return -1000
    if lost:
        if w:
            c=old(tau*100/(100-w),0,e)
            extra=(1-w/100)*ln(c)+w/100*ln(one(100*tau/w)[0])+float(tau*MAX)
        else:extra=ln(end(tau,0,e,0)[0])
    else: extra=ln(end(tau,a,e,w)[0])
    return (float(tau*(23915804-base-delta))-ln(z*v*images(tau))-extra)/log(2)+e-12
if __name__=='__main__':
 for n,a,e,lost in [(6,0,123,True),(8,3,154,False),(0,22,0,False)]:
    for i in ([50,60,70,80,90,100,110,120,130,140,150,160] if n else [65,75,85,95,105,115,125,135,145,155,165,175,185]):
        ws=([0,10,15,20,25,30,35,40] if n==6 else [0] if n else [0,10,15,20,25,30,35,40,45])
        scores=[]
        for b,m in [(16,F(1)),(-1,pow2(-52)),(-2,t.r.p.challenge_mass(2)),(-8,t.r.p.challenge_mass(8))]:
            bits0=-ln(m)/log(2)
            v,w=max((case(n,a,e,b,i,8,w,lost=lost)+bits0,w) for w in ws)
            scores.append((round(v,1),w))
        print(n,i,scores,round(ln(old(F(i,10**6),a,e)),1),flush=True)
