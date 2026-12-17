from collections import Counter
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import ceil,comb,factorial,pi,sin
from pathlib import Path
from random import Random
import unittest,json
import partial as p
import harmonic as h
from test_planes import reprice,partial,val,moment
getcontext().prec=66
HERE=Path(__file__).resolve().parent
def saved(name):return json.loads((HERE/(name+'.json')).read_text())
q=D(2**32-99)
B=115248
MAX=344960-B

@lru_cache(None)
def scalar(x):
    z=sum((x*(i*i-D('85.5'))).exp() for i in range(-16,16))/32
    return (D(2**32)/q)*z**6*sum((x*(k-D('1.5'))).exp() for k in (0,1,1,4))/4

@lru_cache(None)
def grouped(x,k):
    u=x*128/k
    masses=[]
    for start in range(4):
        powers=[1+int((start+j)%4!=0) for j in range(k)]
        first=second=D(1)
        for a in powers:
            first*=scalar(u*a)
            second*=scalar(2*u*a)
        masses.append(first+8*((q**k-1)*second).sqrt()/q**4)
    return (sum(v.ln() for v in masses)/4).exp()

@lru_cache(None)
def majorant(x):
    def product_mean(v):
        avg=peak=(-(D('514.5')-4)*v).exp()
        for _,a,b in h.H:
            y=b*v
            r=y.exp()*y**13/factorial(13)
            coeff=sum(comb(4*i,2*i)*(y/16)**i/factorial(i) for i in range(13))
            avg*=(a*v).exp()*(r+coeff)
            peak*=((a+b)*v).exp()*(1+r)
        return avg,peak
    m1,r1=product_mean(x)
    m2,r2=product_mean(2*x)
    return m1**32*m2**96+8*r1**32*r2**96/q**4

def price(s,k):
    if k==0:return s*MAX
    if k==129:return majorant(D('.000465')).ln()+(s-D('.000465'))*MAX
    if k==128:return majorant(s).ln()
    return grouped(s,k).ln()

class Rows(unittest.TestCase):
    def test_indices(self):
        for row,expected in [(1,53),(2,80)]:
            sites=p.samples(row)
            self.assertEqual(len(sites),expected)
            for j in sites:
                self.assertTrue(all((3*j+k)//512==row for k in (0,1,2)))
                if row==1:self.assertTrue(171<=j<224)
                if row==2:self.assertTrue(432<=j<=511)
    def test_stalls(self):
        v=[F(1)]+[F(0)]*32
        for n in range(2,81):
            step=[F(0)]*33
            for i,a in enumerate(v):
                stay=F(1,2**(12*(32-i)))
                step[i]+=a*stay
                if i<32:step[i+1]+=a*(1-stay)
            v=step
            self.assertEqual(sum(v),1)
            if n>=33:self.assertLess(sum(v[:32]),p.fail(n))
        self.assertLess(p.SPANS,F(1,2**245))
        self.assertLess(p.t.transfer(p.SPANS),F(1,2**223))
    def test_coset_intersections(self):
        points=list(product(range(0,16,2),repeat=3))
        for a,b,c in [(5,0,0),(3,5,-7),(7,-1,13)]:
            freqs=Counter((a*x+b*y+c*z)%257 for x,y,z in points)
            self.assertLessEqual(max(freqs.values()),8**2)
        self.assertEqual(8**4,2**12)
    def test_harmonics(self):
        rng=Random(1972)
        self.assertEqual(h.check(),saved('harmonic'))
        modulus=int(q)
        self.assertLess(24*sum(n for n,a,b in h.H),modulus)
        for j,(n,a,b) in enumerate(h.H):
            self.assertGreater(n,24*sum(m for m,_,_ in h.H[j+1:]))
            for d in range(17):
                err=h.check()[j][3]/10**6
                self.assertLessEqual(d*d,a+b*sin(pi*max(d-err,0)/32)**4)
        for y in [0,modulus//2,-(modulus//2)]+[rng.randint(-modulus//2+1,modulus//2) for j in range(4096)]:
            v=y
            for n,a,b in h.H:
                d=(v+16)%32-16
                v=(v-d)//32
                self.assertLessEqual(d*d,a+b*sin(pi*((n*y)%modulus)/modulus)**4)
            self.assertLessEqual(v*v,4)
    def test_constant_terms(self):
        for j in range(13):
            avg=sum(sin(pi*k/97)**(4*j) for k in range(97))/97
            self.assertAlmostEqual(avg,comb(4*j,2*j)/16**j)
        for i in [320,405,440,465,500,620,790]:
            x=D(i)/10**6
            self.assertTrue(0<=val(h.harmonic(F(x)))/majorant(x)-1<D(256)/2**72)
            for k in range(4,8):
                self.assertTrue(0<=val(p.groups(F(x),k))/grouped(x,k)-1<D(256)/2**72)
    def test_single_bounds(self):
        for j,i,k,b in saved('partial')['tails']:
            x=D(i)/10**6
            self.assertEqual(int((x*(j-2*B)/2-price(x,k))/D(2).ln()),b)
        self.assertEqual([max(int((D(i)*(j-2*B)/2000000-grouped(D(i)/10**6,k).ln())/D(2).ln())
                        for i in range(120,851,5) for k in (4,5,6,7)) for j in [400000,500000]],[16,37])
    def test_defect_order(self):
        rng=Random(2051)
        for _ in range(12):
            columns=[(rng.randrange(1,3),tuple(rng.randrange(5) for _ in range(3))) for i in range(6)]
            vectors=list(product(range(5),repeat=3))
            data=[tuple(sum(i*j for i,j in zip(x,v))%5 for x in vectors) for w,v in columns]
            def selected(s):return Counter(tuple(data[i][j] for i in s) for j in range(125))
            pivots=[]
            for i in sorted(range(6),key=lambda j:-columns[j][0]):
                if len(selected(pivots+[i]))>len(selected(pivots)):pivots.append(i)
            self.assertEqual(len(set(selected(pivots).values())),1)
            score=lambda s:sum(columns[i][0] for i in s)
            sets=[[i for i in range(6) if (mask>>i)&1] for mask in range(64)]
            self.assertEqual(score(pivots),max(score(s) for s in sets if len(selected(s))==5**len(s)))
    def test_full_pricing(self):
        table=saved('budget')
        for images,key in enumerate(['ten_images','all_images']):
            row=table[key]
            self.assertEqual(len(row['records']),190)
            charges=[]
            for a,mode,e,idx,b,i,w,k,slope,base,raw,final in row['records']:
                flag=(a==3 and e!=154) or (a==1 and e==122)
                p11=int(mode==0 and a!=2)
                rate,j,mg,t=reprice(a,mode,e,int(flag),p11,b,i,False)
                j+=(18 if images else 2)*B
                self.assertEqual(ceil(rate*10**12),slope)
                self.assertEqual(ceil(j),base)
                x=D(p.t.WEIGHTS[a][0])/100
                if w:
                    self.assertEqual(e,0)
                    f=D(w)/100
                    mg-=partial(4,t,0,False).ln()
                    mg+=(1-f)*partial(4,t/(1-f),0,False).ln()+f*price(2*t/f,k)
                    if not images:
                        mg+=4*x*((1-f)*moment(8,t/x/(1-f)).ln()-moment(8,t/x).ln())
                else:mg+=2*MAX*t
                if images:mg+=4*x*moment(4,t/x).ln()
                bits=(t*(row['limit']-j)-mg)/D(2).ln()
                self.assertEqual(max(0,int(bits)),raw)
                prev=0 if not idx else p.t.r.grid[min(idx-1,9)]
                m=D(2)**(-prev-e)
                if b<0:m=min(m,D(2)**-e*val(p.t.r.p.challenge_mass(-b)))
                scaled=max(D(0),(11*bits-24)/12,(9*bits-6)/10)
                cost=scaled-(m*D('1.009')*4096).ln()/D(2).ln()
                self.assertEqual(max(0,int(cost)),final)
                charges.append(D(2)**(-cost))
            total=sum(charges)+val(p.t.PRE+p.t.END+p.t.transfer(p.SPANS))+D(2)**-184
            self.assertEqual(ceil(total*2**170*10**6),row['millionths'])
            self.assertLess(total,D(2)**-row['bits'])
        self.assertEqual(table['all_images']['max_raw'],385083923)
        small=next(r for r in table['sensitivity'] if r['limit']==24500000)
        self.assertEqual((small['max_raw'],small['including_retry']),(405306370,170))
        for w,intercept,bits,extra in table['at_full_rank']:
            self.assertTrue(intercept+49152+ceil(F(w*989,10**6))==24950000)
            self.assertEqual(24520000-intercept,extra)
        self.assertEqual([r[2] for r in table['at_full_rank']],[172,155,117,101,80,65])
if __name__=='__main__':unittest.main(verbosity=2)
