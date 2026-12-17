"""Independent high-precision evaluation using the previous decimal moment functions."""
import sys,json
from decimal import Decimal as D, getcontext
from functools import lru_cache
from math import comb
from pathlib import Path
import pricing as p
import universal as u
sys.path.insert(0,str(p.ROOT/'coupling'))
from test_rows import price
from test_planes import charge,c0,c1
from decimal_bound import moment,recurrence,val,partial

getcontext().prec=66
q=D(2**32-99)
Q=q**4
DEN=D('1.001')
CAP=229712
SCALE=2**170*10**6
HERE=Path(__file__).resolve().parent

@lru_cache(None)
def four(x,n,a,e):
    if n in (10,11):return partial(4,x,123,True)
    mass=D(1) if n==6 else D(2)**-e
    factor=D(2)**-{22:0,11:67,7:89,5:126,3:142}[a]
    maximum=(4*CAP*x).exp()
    @lru_cache(None)
    def best(g,b):
        if g==256:return b*maximum
        k=128//g
        d=6-int(n==6)-int(g>16)
        chi=factor*(q**k-1)*((Q-1)/(Q-2))**(d+1)*recurrence(a,1,d)
        w=(moment(1,x*4*g).ln()/g).exp()
        options=[best(2*g,b),w*(b+chi)]
        if chi<b:
            c=(2*moment(1,x*2*g).ln()/(3*g)).exp()
            poly=b+4*c*(b*chi).sqrt()+chi*sum(comb(4,j)*c**j for j in range(2,5))
            options.append(poly*(4*moment(1,x*g).ln()/g).exp()+min(2*w*chi,best(g*2,chi)))
        return min(options)
    charge4=D('1.003')*best(16,mass)/mass
    return charge4 if n==6 else min(maximum,charge4)

@lru_cache(None)
def cost(n,a,e,i,y,w,k):
    ns,nw,extra,mode=((4,0,0,1),(4,0,0,8),(4,0,0,32),(3,0,1,1),(3,0,1,8),(3,0,1,32),
                       (2,0,0,0),(0,3,1,32),(0,3,0,32),(3,0,0,32),(2,0,0,16),(3,0,0,0))[n]
    x=D(i)/10**6
    u=x*100/(100-y)
    p9=DEN*(D(513)/512)**32*moment(1,x*100/y)
    ps=DEN*((D(9)/8)**16*moment(1,2*u).sqrt())**ns*((D(3)/2)**16*moment(1,8*u)**(D(1)/8))**nw
    if extra:ps*=(D(9)/8)**8*moment(1,16*u)**(D(1)/16)
    if mode:
        if mode==1:ph=(D(257)/256)**8*moment(1,4*u)**(D(1)/4)
        if mode==8:ph=(D(65)/64)**8*moment(1,16*u)**(D(1)/16)
        if mode==16:ph=(D(17)/16)**8*moment(1,4*u)**(D(1)/4)
        if mode==32:ph=(D(9)/8)**4*moment(1,32*u)**(D(1)/32)
        ps*=ph+D(2)**-500*(2*u*114912).exp()
    lg=(y*p9.ln()+(100-y)*ps.ln())/100+7*DEN.ln()+moment(96,x).ln()
    lg+=four(x*100/(100-w),n,a,e).ln()*(100-w)/100
    if w:
        assert n in (0,6,10,11) and (e==0 or n!=0)
        lg+=price(x*100*(1 if n==10 else 2)/w,k)*w/100
        if n==10:lg+=CAP*x
    else:lg+=2*CAP*x
    paid=103+ns+nw+extra+int(mode>0)
    return lg,9815400+paid*115248+(108-paid)*344960

@lru_cache(None)
def response(b,i,y):
    z=D(400-y)/400
    u=D(i)/10**6/z
    g,v,h=charge(b,1,u*1025/1024)
    return 512*z*g.ln(),v/u*c0+D(11250000)/2048,D(1)/1024+h/u+v/u*c1+D(114688)/(2048*11250000)

def verify(direct=False):
    saved=json.loads((HERE/('universal.json' if direct else 'grid.json')).read_text())
    if direct:
        case=saved['cases'][1]
        case.update(low=case['charge'],high=case['charge'])
    rows=saved['cases'][1]['low']['rows']
    assert len(rows)==47*19
    table=list(p.prepare(u.choice if direct else p.choice))
    ms=[val(m) for _,_,m in p.bands()]
    totals=[val(p.PRE)]*2
    for left,right,record in zip(rows,saved['cases'][1]['high']['rows'],table,strict=True):
        line,m,x,c,b0=record
        assert tuple(left[:-2])==tuple(right[:-2])==line
        n,a,e,idx,b,i,y,w,k,ss,bb=line
        lg,base=cost(n,a,e,i,y,w,k)
        resp,add,rate=response(b,i,y)
        assert rate*10**12<=ss and ss-rate*10**12<1
        assert base+add<=bb and bb-base-add<1
        assert 0<=val(b0)-base-add<D('1e-14')
        assert 0<=val(c).ln()-lg-resp<D('1e-12'),(n,a,idx,lg+resp-val(c).ln())
        weight={6:9/Q,10:1/Q,11:8/Q}.get(n,D(2)**-e)
        for j,lim in enumerate([23842948 if direct else 23812948,23842948]):
            v=(lg+resp+val(x)*(base+add-lim)).exp()
            pay=D('1.009')*min(1,v)*weight*4096*ms[idx]
            assert pay<=D(2)**-(left if j==0 else right)[-1]+D('1e-90')
            totals[j]+=pay
    tail=totals[0]*D('.994')**4096+totals[1]+D('.971')**4096+D(2)**-200
    if direct:tail=totals[0]+D(2)**-200+D(2)**-237
    for x,r in zip([*totals,tail],[saved['cases'][1][a]['ppm'] for a in ['low','high']]+[saved['cases'][1]['ppm']],strict=True):
        assert 0<=r-x*SCALE<1
    return len(rows),str(tail*SCALE)
if __name__=='__main__':print(verify(),verify(True))
