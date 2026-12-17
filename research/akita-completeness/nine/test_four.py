import unittest,json
from collections import Counter
from math import ceil,factorial
from fractions import Fraction as F
from pathlib import Path
from itertools import product
from functools import lru_cache
from decimal import Decimal as D,localcontext
import four as m
from test_trio import val,dm
here=Path(__file__).resolve().parent
data=json.loads((here/'bounds.json').read_text())
@lru_cache(None)
def moment(n,t):
    def top(w):
        return sum((w*t*(i*i-D('1.5'))).exp() for i in (0,1,1,2))/4
    return dm(n,t)*top(1)**(32*n)*top(2)**(96*n)
@lru_cache(None)
def cap(side):
    k,u,d,g=(102,D('0.0018'),414,142000) if side else (156,D('0.0022'),560,108000)
    return factorial(k)*(moment(2,u)+moment(2,-u))/(g*u)**k+D(2)**(-d)*(D(459648)/g)**k
@lru_cache(None)
def truncated(t,side):
    k,d,g=(102,414,142000) if side else (156,560,108000)
    y=t*459648
    error=y.exp() if y<=k else (k+1)*y**k/factorial(k)
    return moment(2,t)+moment(2,-t)+(g*t).exp()*cap(side)+D(2)**(-d)*error
def ratios(p,r):
    a,b,c,d=r
    return pow(b,-1,p),pow(a,-1,p),d*pow(a*b*c,-1,p)%p
class Four(unittest.TestCase):
    def test_hash_and_leakage(self):
        inputs=list(product(range(2),repeat=8))
        delta=F()
        collision=F()
        for mask in inputs:
            counter=Counter((x[1]^x[2],sum(a*b for a,b in zip(x,mask))%2) for x in inputs)
            delta+=sum(abs(F(counter[y],256)-F(1,4)) for y in product(range(2),repeat=2))/256
            collision+=sum(F(k,256)**2 for k in counter.values())/256
        self.assertEqual(delta,F(2,256))
        self.assertEqual(collision,F(1,4)+F(1,256)*F(1,2))
        self.assertLessEqual(delta**2,F(2*2,256))
    def test_seed_dependent_leakage_fails(self):
        inputs=list(product(range(2),repeat=6))
        for a in inputs[1:]:
            h=[sum(r*s for r,s in zip(x,a))%2 for x in inputs]
            self.assertEqual(set(u^v for u,v in zip(h,h)),{0})
            self.assertEqual(h.count(0),32)
    def test_image_offset_difference(self):
        p=7
        B=list(product(range(2),repeat=3))
        seeds=list(product(range(p),repeat=3))
        def dot(a,b):return sum(x*y for x,y in zip(a,b))%p
        def f(b):return dot((1,4,6),b)
        for x in B:
            for y in B:
                if x==y:continue
                counts=Counter((dot(a,x)-dot(a,y)+3*(f(x)**2-f(y)**2))%p for a in seeds)
                self.assertEqual(counts,Counter({j:49 for j in range(p)}))
    def test_collision_needs_disjoint_taps(self):
        for a in range(7):
            self.assertEqual({(a*b+6*(a*b))%7 for b in range(7)},{0})
    def test_face_ratios(self):
        p=7
        for a,b,c,d in product(range(1,p),repeat=4):
            self.assertEqual(ratios(p,(a,b,c,d)),tuple(x*pow(a*b*c,-1,p)%p for x in (a*c,b*c,d)))
        count=Counter(ratios(p,r) for r in product(range(1,p),repeat=4))
        self.assertEqual(len(count),6**3)
        self.assertEqual(set(count.values()),{6})
    def test_extension_needed(self):
        count=Counter(ratios(7,r) for r in product(range(1,6),repeat=4))
        self.assertGreater(len(set(count.values())),1)
        self.assertNotEqual(count[(1,1,1)]*count[(1,2,2)],count[(1,1,2)]*count[(1,2,1)])
    def test_half_weights(self):
        for start in (0,8):
            phys=[j+16*k for j in range(start,start+8) for k in range(8)]
            self.assertEqual(Counter(1 if i%4==0 else 2 for i in phys),{1:16,2:48})
            self.assertEqual(len(phys)*32,2048)
    def test_three_input_separation(self):
        F1=set(range(64))
        A={512*i+j for i in range(8) for j in range(80,144)}
        C={512*i+j for i in range(8) for j in range(208,240)}
        self.assertEqual(len(A|F1|C),832)
        self.assertTrue(all(i%512 not in range(80,272) for i in range(6*512+272,6*512+384)))
    def test_cap_and_error(self):
        with localcontext() as ctx:
            ctx.prec=72
            self.assertLessEqual(cap(True),val(m.SIDE))
            self.assertLessEqual(cap(False),val(m.CAP))
            for s in (D('0.0002'),D('0.0006'),D('0.0011')):
                for side in (False,True):
                    self.assertLessEqual(truncated(s,side),val(m.clipped(F(s),side)))
    def test_all_bands(self):
        with localcontext() as ctx:
            ctx.prec=64
            ln2=D(2).ln()
            den=D('1.001')
            self.assertEqual(len(data['joint']['rows']),11)
            for row in data['joint']['rows']:
                h=row['h']
                mode=row['mode']
                d=98 if h else 92
                a=d-16
                self.assertEqual(len(row['bands']),19)
                for b,i,k,_ in row['bands']:
                    t=D(i*a)/10**8
                    u=t*100/16
                    s=t*100/28
                    j=ceil(F(i*a,d))
                    response=256*(a*val(m.r.anchor(b,i)).ln()+d*val(m.r.anchor(b,j)).ln())
                    images=6*(moment(2,u)+D(2)**-1500*(459648*u).exp()).ln()
                    images+=4*truncated(u,True).ln()+4*truncated(u,False).ln()
                    sides=h+int(mode==-1)
                    p9=den*(D(513)/512)**32*moment(1,t*100/8)
                    ps=den*((D(9)/8)**16*moment(1,2*s).sqrt())**sides
                    if mode==1:ph=(D(257)/256)**8*moment(1,4*s).sqrt().sqrt()
                    if mode==8:ph=(D(65)/64)**8*moment(1,16*s).sqrt().sqrt().sqrt().sqrt()
                    if mode>0:ps*=ph+D(2)**-500*(2*s*114912).exp()
                    if mode==0 and h==0:ps*=(D(3)/2)**16*moment(1,8*s).sqrt().sqrt().sqrt()
                    logbound=(response+16*images+8*p9.ln()+28*ps.ln())/100
                    logbound+=5*den.ln()+moment(4,t).ln()
                    ok=33+sides+int(mode>0)
                    ok+=int(mode==0 and h==0)
                    charge=9805824+ok*115248+(36-ok)*344960
                    logbound-=t*(15260000-charge)
                    self.assertEqual(max(0,int(-logbound/ln2)),k)
    def test_missing_positions(self):
        for missing in [set(range(0,64,4)),set(range(128,192,4)),set(range(0,32,4))|set(range(128,160,4))]:
            columns=Counter()
            for bit in range(32):
                for slot in missing:
                    col,physical=divmod(256*bit+slot,128)
                    lane,basis=divmod(physical,4)
                    columns[col,lane,basis]+=1
            self.assertEqual(sum(columns.values()),512)
            for lane in range(32):
                self.assertLessEqual(len({b for col,l,b in columns if l==lane}),1)
        self.assertEqual({i%4 for i in (4,133)},{0,1})
    def test_mask_cost(self):
        self.assertEqual(m.PAIR_EXCEPTION,F(156,2**272))
        self.assertEqual(m.HALF_EXCEPTION,F(1,2**268))
        self.assertLess(m.BAD,F(1,2**53))
        self.assertLess(m.WEAK,F(1,2**111))
        self.assertLess(m.EXCEPT,F(1,2**202))
    def test_ledger(self):
        self.assertEqual(15260000+1300000+49152+data['remaining'],24950000)
        self.assertEqual(data['remaining']-data['mean_ceiling'],42991)
        self.assertEqual(data['joint']['bits'],172)
        self.assertEqual(data['histogram']['bits'],172)
    def test_transfer(self):
        self.assertLess(F(2**12-13,256),16)
        self.assertLess(F(11,4)**16,2**24)
        for k in [0,60,125,197]:
            z=F(1,2**k)
            b=m.transfer(z)*F(1000,1009)
            self.assertTrue(b==1 or b**12>=2**24*z**11 or b**10>=64*z**9)
    def test_selected_with_history(self):
        reject=F(960637,10**6)
        self.assertLess(1/(1-reject),26)
        self.assertLess(reject**4096,F(1,2**237))
    def test_reference_tail(self):
        ref=json.loads((here/'reference.json').read_text())
        self.assertEqual(ref['rings'],72)
        self.assertEqual(ref['threshold'],data['remaining'])
        self.assertGreater(ref['lower_per_billion']*4096,10**9)
if __name__=='__main__':unittest.main()
