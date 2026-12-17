from collections import Counter
from decimal import Decimal as D,localcontext
from itertools import product,combinations
from functools import lru_cache
from fractions import Fraction as F
from math import ceil
from pathlib import Path
import json,unittest
import joint as j
import isolation,locations
from test_edges import side,truncated,val,moment,rec,intervals
here=Path(__file__).resolve().parent
data=json.loads((here/'bounds.json').read_text())
layout=json.loads((here/'layout.json').read_text())

@lru_cache(None)
def rec7(k,d):
    if not d:return D(2)**(-7*k)
    if k==1:return rec7(2,d-1)
    return rec7(2*k,d-1)+D(k*(k-1))*D(2)**-128*rec7(k-1,d-1)
def check_numbers(case):
    n=case['row_count']-6
    q=D(2)**32-99
    Q=q**4
    r=(Q-1)/(Q-2)
    den=D('1.001')
    for row in case['rows']:
        h,mode,e,p8,p11=[row[key] for key in ('h','mode','endpoint_bits','scalar8','scalar11')]
        gamma=D(32) if e==152 else D(1)/8
        m=D(2)**-e
        x,y,w={4:(18,8,20),3:(18,4,24),2:(20,8,12),1:(18,4,24)}[h]
        ns,nw={4:(4,0),3:(3,0),2:(2,0),1:(0,3)}[h]
        d=100-y//4
        a=d-x
        for b,i,k,_ in row['bands']:
            t=D(i*a)/10**8
            u=t*100/x
            s=t*100/w
            ix=ceil(F(i*a,d))
            response=256*(a*val(j.r.anchor(b,i)).ln()+d*val(j.r.anchor(b,ix)).ln())
            images=14*(moment(2,u)+D(2)**-1500*(459648*u).exp()).ln()
            images+=4*(side(u).ln()+truncated(u,False).ln()+moment(2*n,u).ln())
            p9=den*(D(513)/512)**32*moment(1,t*100/y)
            ps=den*((D(9)/8)**16*moment(1,2*s).sqrt())**ns
            ps*=((D(3)/2)**16*moment(1,8*s)**(D(1)/8))**nw
            if p8:ps*=(1+gamma)**8*moment(1,16*s)**(D(1)/16)
            if mode==1:ph=(D(257)/256)**8*moment(1,4*s)**(D(1)/4)
            if mode==8:ph=(D(65)/64)**8*moment(1,16*s)**(D(1)/16)
            if p11:ph=(1+gamma)**4*moment(1,32*s)**(D(1)/32)
            if mode>0 or p11:ps*=ph+D(2)**-500*(2*s*114912).exp()
            value=(response+x*images+y*p9.ln()+w*ps.ln())/100
            value+=7*den.ln()+moment(4,t).ln()
            maxcost=(n*t*229712).exp()
            bad=48*(32 if h==2 else 64)*6*2**24/Q
            def grid(groups):
                return moment(1,n*groups*t)**(D(1)/groups)
            if h==2:
                factor=den*(grid(32)*(1+(Q-1)*r**5*rec(4,1))+bad*maxcost)
            else:
                opt=grid(16)*(m+(Q**2-1)*r**6*rec(6,1))
                for g in [32,64]:
                    opt=min(opt,grid(g)*(m+(q**(128//g)-1)*r**6*rec(5,1)))
                extra=grid(32)*(min(m,bad)+bad*(Q-1)*r**6*rec7(1,5))
                extra+=maxcost*min(m,bad*D(2)**-30)
                factor=D('1.002')*(opt+min(bad*maxcost,extra))/m
            value+=min(maxcost,factor).ln()
            count=49+9*n+ns+nw+int(mode>0)+p8+p11
            value-=t*(case['limit']-9805824-count*115248-((6+n)*9-count)*344960)
            yield k,max(0,int(-value/D(2).ln()))

class Nine(unittest.TestCase):
    def test_tail(self):
        cols={i for i in range(1024) if 3 in [(3*i+k)//512 for k in range(3)]}
        self.assertEqual(cols,set(range(512,683)))
        self.assertTrue(all(432<=j<688 for j in cols))
        self.assertFalse(all(432<=j<688 for j in range(682,854)))
    def test_affected_slices(self):
        for h in range(40,105,2):
            self.assertIn(82+h//8,range(86,97))
        self.assertEqual({(1024*b+c-15808)//128 for b in range(18,22) for c in range(1024)},set(range(20,53)))
        self.assertNotIn(59,range(20,53))
        self.assertEqual(layout['active_choices'],102)
        self.assertEqual(sum(len(v) for v in locations.slots().values()),306)
    def test_reads(self):
        r=set()
        for k in (*locations.slots(),109):
            for i in range(128):
                s=3*((15808+k*128+i)%1024)
                if any(x//512 in (0,3,5) for x in range(s,s+3)):r.add(k)
        self.assertEqual(sorted(r),layout['needed'])
    def test_recover_order(self):
        for a,taps in enumerate(layout['paths']):
            unseen={i for k in taps for i in range(k,k+3)}
            self.assertEqual(len(unseen),12)
            for k in taps:
                self.assertTrue(0<=k<=13 and k%3==a)
                self.assertNotIn((k+8)%16,unseen)
                unseen-=set(range(k,k+3))
        self.assertIn(8,set(range(6,9)))
    def test_crt(self):
        q=4294967197
        i=983270775
        self.assertEqual(i*i%q,q-1)
        for d in (128,256,2048):
            self.assertEqual(pow(q,d//2,2*d),1)
            self.assertNotEqual(pow(q,d//4,2*d),1)
        for k in range(2048):
            s=(k+1)%2048
            left=(-1 if k==2047 else 1)*pow(i,s//1024,q)
            right=pow(i,k//1024+int(k%1024==1023),q)
            self.assertEqual(left%q,right%q)
    def test_shifted_dual(self):
        x=(2,5,7,3)
        y=(1,4,0,-3)
        dot=lambda a,b:sum(t*u for t,u in zip(a,b))
        self.assertEqual(dot((-x[-1],*x[:-1]),y),dot(x,(*y[1:],-y[0])))
    def test_mask_conditioning(self):
        q=5
        exact=Counter()
        for h,y in product(range(q),repeat=2):
            out=((h+1)*y+h*h)%q
            if h!=4:exact[h,out]+=1
        self.assertEqual(set(exact.values()),{1})
        self.assertEqual(len(exact),20)
        self.assertEqual(len({(5*y+16)%q for y in range(q)}),1)
    def test_cycle_count(self):
        for n,w in [(5,2),(6,4),(7,5)]:
            out=Counter()
            for supp in combinations(range(2*n),w):
                x=Counter(v%n for v in supp)
                for d in range(4):
                    if not any(x[u] and sum(x[(u-d+t)%n] for t in range(4))==1 for u in x):
                        out[d]+=1
            for d in range(4):self.assertEqual(isolation.count(d,n,w),out[d])
    def test_window_translation(self):
        for p,d,k in product(range(128),range(4),range(16)):
            src=(4*k+d-p)%128
            for x in range(4):
                self.assertEqual((4*k+x-src)%64,(p-d+x)%64)
            self.assertEqual((src+p)%128,4*k+d)
    def test_carries(self):
        for e,f in product((-1,1),repeat=2):
            for offset in range(16):
                keys={((x+e*y),((f*(x-e*y)+offset+8)//16))
                      for x,y in product(range(-8,8),repeat=2)}
                self.assertLessEqual(len(keys),60)
            self.assertEqual(sum(1+ceil((15-abs(d))/8) for d in range(-15,16)),73)
            self.assertLess(F(73,256)**4,F(1,128))
    def test_lost_axis(self):
        for k,v in product(range(9),range(2)):
            width=16 if k<3 else 8
            self.assertEqual(sum(any((i>>k)&1==v for i in g) for g in intervals(3,width)),32)
    def test_class_bounds(self):
        self.assertEqual(data['remaining'],2590848)
        self.assertEqual(data['mean'],3111696)
        self.assertEqual(data['earlier_remaining'],3850848)
        self.assertEqual(len(data['selected']['rows']),14)
        self.assertGreaterEqual(data['selected']['bits'],174)
    def test_decimal(self):
        with localcontext() as ctx:
            ctx.prec=64
            for name in ('selected','histogram','earlier'):
                checks=list(check_numbers(data[name]))
                self.assertEqual(len(checks),266)
                for a,b in checks:self.assertEqual(a,b)
if __name__=='__main__':unittest.main()
