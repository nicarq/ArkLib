import unittest,json
from collections import Counter
from pathlib import Path
from decimal import Decimal as D, getcontext
from functools import lru_cache
from math import comb,ceil
from random import Random
import planes as p
from decimal_bound import partial,side,truncated,val,moment
getcontext().prec=66
HERE=Path(__file__).resolve().parent
def saved(n):
    return json.loads((HERE/(n+'.json')).read_text())
M=38192
rho=D('.638')
c0=114688*62*D('21.25')+304*81685*(1+1/D('.15'))
c1=D('1.15')
target=c0+c1*1100000000
@lru_cache(None)
def proj(w,d):
    def rate(m):
        n=max(0,(w-4*m)//2)
        r=rho**4
        return sum(comb(n,k)*r**(n-k)*(1-r)**k for k in range(min(d-m,n)+1)).sqrt()
    return max(map(rate,range(d+1)))
@lru_cache(None)
def costs(g):
    def count(k):
        return 254 if k==16 else 2*(465//sum(31-h*k for h in range(1,31//k+1)))
    def masses(k):
        return count(k)-(count(k-1) if k>g else 0)
    def bonus(k):
        return max(factors(k))
    k=86+64+127*(D('.25')+D('1.733')*37**2*proj(31,2))
    v=416*sum((i*i-D('85.5'))**2 for i in range(-16,16))/32/M**2
    v+=rho**31+rho**62+1/D(341)**2
    for j in range(g,17):
        k+=masses(j)*min(86,83*D('1.733')*proj(2*j,2))
        v+=D(416)/224**2*2048/10571*masses(j)*bonus(j)*rho**(2*j)
    return ceil(2*k),v
@lru_cache(None)
def cap(sign,L,h):
    def term(w,i):
        f=max if sign==1 else min
        return sum((D(w*L*sign)*(f(k,16-k)**2-D('85.5'))/M).exp() for k in range(i,16,2))/8
    return (-L*h).exp()*max(term(1,i) for i in [0,1])**32*max(term(2,i) for i in [0,1])**96
@lru_cache(None)
def charge(b,sign,t):
    s=t*2/1025
    a=1/D(5 if b<=-7 and sign==1 else 6)
    k,v2=costs(max(1,-b))
    h,L=(42,234) if sign<0 else ((49,110) if b<0 else (51,130) if b<=40 else (50,120))
    h=D(h)/100
    x=t*M
    u=x*h
    r=u.exp()-1
    if b>0:
        v=list(map(val,p.old.raw(b)))
        m3=v[3]+(sign-1)*25*sum((i*i-D('85.5'))**3 for i in range(-16,16))
        main=1+x*rho**31+v[2]*t*t/2+m3*t**3/6+v[4]*(r-u-u**2/2-u**3/6)/(M*h)**4
        cross=v[2]*t*t+m3*t**3+v[4]*(r**2-u*u-u**3)/(M*h)**4
    else:
        main=1+x*rho**31+v2*(r-u)/h**2
        cross=v2*(r/h)**2
    main+=D('.375')*x*cap(sign,L,h)/(L-x)*(u+D(1)/(4*a)).exp()
    lam=(k*target/(512*cross)).sqrt()
    drift=37*proj(31,1)
    main+=s*((28672+drift*20000)/512+lam*cross/2)
    v=s/512*(drift*114688/80000+k/(2*lam)+2*a*(r+1)*s*k)
    return main,v,a*s*s*53816
def reprice(h,mode,e,extra,p11,b,i,conditional):
    x,y,w=p.old.WEIGHTS[h]
    ns,nw=p.old.m.SHAPES[h]
    d=100-y//4
    a=d-x
    t=D(i*a)/10**8
    u=t*100/x
    s=t*100/w
    den=D('1.001')
    p9=den*(D(513)/512)**32*moment(1,t*100/y)
    ps=den*((D(9)/8)**16*moment(1,2*s).sqrt())**ns*((D(3)/2)**16*moment(1,8*s)**(D(1)/8))**nw
    if extra:ps*=(D(9)/8)**8*moment(1,16*s)**(D(1)/16)
    if mode==1:ph=(D(257)/256)**8*moment(1,4*s)**(D(1)/4)
    if mode==8:ph=(D(65)/64)**8*moment(1,16*s)**(D(1)/16)
    if p11:ph=(D(9)/8)**4*moment(1,32*s)**(D(1)/32)
    if mode>0 or p11:ps*=ph+D(2)**-500*(2*s*114912).exp()
    images=14*(moment(2,u)+D(2)**-1500*(459648*u).exp()).ln()
    images+=4*(side(u).ln()+truncated(u,False).ln()+moment(8,u).ln())
    resp=alpha=beta=0
    for n in [a,d]:
        main,V,W=charge(b,1,t*100/n*1025/1024)
        resp+=256*n*main.ln()
        alpha=max(alpha,W*n/(100*t))
        beta=max(beta,V*n/(100*t))
    slope=D(1)/1024+alpha+beta*c1+D(114688)/(2048*11250000)
    paid=85+ns+nw+extra+int(mode>0)+p11
    base=9815400+paid*115248+(90-paid)*344960+beta*c0+D(11250000)/2048
    mg=(resp+x*images+y*p9.ln()+w*ps.ln())/100
    mg+=7*den.ln()+moment(4,t).ln()+partial(4,t,e,h==2).ln()
    if conditional:
        base+=2074464
        mg+=moment(18,t).ln()
    return slope,base,mg,t

def factors(d):
    for b in range(2*d//3+1):
        n=2*(d-b)
        m=n-b
        chord=1-(D('.75')*n-b)/m*(1-rho**m) if m else D(1)
        yield D('.54')**b*min(1,D(512)/416*chord)

class Planes(unittest.TestCase):
    def test_chord(self):
        for d in range(1,32):
            for b in range(2*d//3+1):
                n=2*(d-b)
                m=n-b
                for N in range(n+1):
                    y=0 if N<b else p.rho**(N-b)
                    chord=1-(p.F(N-b,m)*(1-p.rho**m) if m else 0)
                    self.assertLessEqual(y,chord)

    def test_band_lines(self):
        lines=saved('planes')['lines']
        self.assertEqual(len(lines),38)
        for r in lines:
            t=D(r['tilt'])/10**6
            main,V,W=charge(r['band'],r['sign'],t)
            z=main+V*target
            self.assertEqual(ceil(z*10**9),r['pivot_ppb'])
            tail=D('.694')*(r['uniform_bits']-r['mass_bits'])
            slope=V*c1/z
            price=(512*slope+W)/t+D(114688)/(2*11250000*1025)
            fixed=(512*(z.ln()-slope*1100000000)+tail)/t+D(11250000)/(2*1025)
            self.assertEqual(ceil(price*1025/1024*10**12),r['slope_ppt'])
            self.assertTrue(0<=r['constant']-fixed*1025/1024<2)
    def test_threshold_and_risk(self):
        record=saved('planes')
        lines=record['lines']
        w=record['max_raw_1185']
        self.assertLessEqual(p.range_at(lines,w)['upper'],11850000)
        self.assertGreater(p.range_at(lines,w+1)['upper'],11850000)
        mass=(D(2**32)/(2**32-99))**8192*(sum(D(2)**(-r['uniform_bits']) for r in lines)+D(2)**-218)
        risk=D('1.009')*4096*(mass**11*2**24)**(D(1)/12)+D(2)**-6906
        self.assertLess(risk,D(2)**-175)
    def test_packing_bonus(self):
        for n in range(1,32):
            self.assertAlmostEqual(float(p.correction(n)),float(max(factors(n))))
        rng=Random(752500000)
        for _ in range(120):
            a=[i+rng.choice([0,128]) for i in rng.sample(range(128),31)]
            gaps=Counter(31-len(set(a)&{(x+k)%256 for x in a}) for k in range(1,256))
            for k in range(1,16):
                self.assertLessEqual(sum(v for i,v in gaps.items() if i<=k),p.count(k))
    def test_support_runs(self):
        for step in (1,2,3,5,9,12,35,97):
            a={(k*step)%256 for k in range(31)}
            gap=[31-len(a&{(x+r)%256 for x in a}) for r in range(1,256)]
            for k in range(1,16):
                self.assertLessEqual(sum(x<=k for x in gap),p.count(k))
    def test_ten(self):
        ten=saved('ten')
        for key in ('ten','conditional'):
            row=ten[key]
            self.assertEqual(len(row['terms']),190)
            for h,mode,e,idx,b,i,rate,base,raw,final in row['terms']:
                flag=(h==3 and e!=154) or (h==1 and e==122)
                p11=int(mode==0 and h!=2)
                slope,u,mg,t=reprice(h,mode,e,int(flag),p11,b,i,key=='conditional')
                self.assertEqual(ceil(slope*10**12),rate)
                self.assertEqual(ceil(u),base)
                v=(t*(row['limit']-u)-mg)/D(2).ln()
                self.assertEqual(max(0,int(v)),raw)
                prev=0 if not idx else p.old.r.grid[min(idx-1,9)]
                m=D(2)**(-prev-e)
                if b<0:m=min(m,D(2)**-e*val(p.old.r.p.challenge_mass(-b)))
                scaled=max(D(0),(11*v-24)/12,(9*v-6)/10)
                cost=scaled-(m*D('1.009')*4096).ln()/D(2).ln()
                self.assertEqual(max(0,int(cost)),final)
        self.assertEqual(ten['conditional']['max_raw'],860311425)

if __name__=='__main__':unittest.main(verbosity=2)
