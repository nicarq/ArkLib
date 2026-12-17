import json,unittest
from itertools import product
from collections import Counter
from decimal import Decimal as D,localcontext
from fractions import Fraction as F
from math import factorial,ceil
from functools import lru_cache
from pathlib import Path
import eight as z
from test_four import val,moment,truncated
from layout import slots
here=Path(__file__).resolve().parent
data=json.loads((here/'bounds.json').read_text())
src=json.loads((here/'rank.json').read_text())

def intervals(row,width):
    full=[3*j-512*row for j in range(1024) if 0<=3*j-512*row<510]
    return [[a for a in full if a//width==(a+2)//width==k] for k in range(512//width)]

@lru_cache(None)
def side(t):
    k,g,u,d=92,156000,D('0.0018'),D(2)**-362
    cap=factorial(k)*(moment(2,u)+moment(2,-u))/(g*u)**k+d*(D(459648)/g)**k
    y=t*459648
    error=y.exp() if y<=k else (k+1)*y**k/factorial(k)
    return moment(2,t)+moment(2,-t)+(g*t).exp()*cap+d*error

@lru_cache(None)
def rec(j,k):
    if j==0:return D(2)**(-11*k)
    if k==1:return rec(j-1,2)
    return rec(j-1,2*k)+D(k*(k-1))*D(2)**-128*rec(j-1,k-1)

def ledgers(row,limit):
    h,mode,e,p8=[row[key] for key in ('h','mode','endpoint_bits','scalar8')]
    den=D('1.001')
    q=D(4294967197)
    Q=q**4
    r=(Q-1)/(Q-2)
    m=D(2)**-e
    lost=h==2
    score=(Q-1)*r**5*rec(4,1) if lost else (Q**2-1)*r**6*rec(6,1)
    bad=32*(32 if lost else 64)*6*2**24/Q
    x,y,w={4:(18,8,20),3:(18,4,24),2:(20,8,12),1:(18,4,24)}[h]
    ns,nw={4:(4,0),3:(3,0),2:(2,0),1:(0,3)}[h]
    d=100-y//4
    a=d-x
    for b,i,k,_ in row['bands']:
        t=D(i*a)/10**8
        u=t*100/x
        s=t*100/w
        j=ceil(F(i*a,d))
        response=256*(a*val(z.r.anchor(b,i)).ln()+d*val(z.r.anchor(b,j)).ln())
        images=14*(moment(2,u)+D(2)**-1500*(459648*u).exp()).ln()
        images+=4*(side(u).ln()+truncated(u,False).ln()+moment(4,u).ln())
        p9=den*(D(513)/512)**32*moment(1,t*100/y)
        ps=den*((D(9)/8)**16*moment(1,2*s).sqrt())**ns
        ps*=((D(3)/2)**16*moment(1,8*s)**(D(1)/8))**nw
        if p8:ps*=(D(9)/8)**8*moment(1,16*s)**(D(1)/16)
        if mode==1:ph=(D(257)/256)**8*moment(1,4*s)**(D(1)/4)
        if mode==8:ph=(D(65)/64)**8*moment(1,16*s)**(D(1)/16)
        if mode>0:ps*=ph+D(2)**-500*(2*s*114912).exp()
        value=(response+x*images+y*p9.ln()+w*ps.ln())/100
        value+=7*den.ln()+moment(4,t).ln()
        maxcost=(2*t*229712).exp()
        divisor=1 if lost else m
        n=32 if lost else 16
        best=moment(1,2*n*t)**(D(1)/n)
        value+=min(maxcost,den*(best*(1+score/divisor)+bad*maxcost/divisor)).ln()
        count=67+ns+nw+int(mode>0)+p8
        value-=t*(limit-9805824-count*115248-(72-count)*344960)
        yield k,max(0,int(-value/D(2).ln()))

class Edges(unittest.TestCase):
    def test_mask(self):
        covered={}
        for r in sorted(list(slots())+[109]):
            for d in range(128):
                for k in range(3):
                    row=(3*((15808+r*128+d)%1024)+k)//512
                    covered.setdefault(row,set()).add(r)
        self.assertEqual(sorted(covered[0]|covered[5]),src['T1_required'])
        for d in range(192,840):
            self.assertTrue(all((3*d+k)//512 in (1,2,3,4) for k in range(3)))
    def test_rank_points(self):
        for r in (0,5):
            for group in intervals(r,16):self.assertGreaterEqual(len(group),4)
        for row in src['rows']:
            n=row['output']
            save=464*4*(row['slots']-row['pivot_cap'])-8192*(1+(n==0))
            self.assertEqual(save,row['exception_bits'])
    def test_source_partition(self):
        p=[(1024*20+i-15808)//16 for i in range(1024)]
        self.assertEqual(set(Counter(p).values()),{16})
        self.assertEqual(sorted({i//8 for i in p}),src['source_rows'])
        self.assertEqual(len(set(p)),64)
    def test_degenerate(self):
        for row in (0,5):
            for k,v in product(range(9),range(2)):
                width=16 if k<3 else 8
                sets=[{a for a in group if (a>>k)&1==v} for group in intervals(row,width)]
                self.assertEqual(sum(bool(x) for x in sets),32)
    def test_image_index(self):
        out=Counter(((x+y)%16,(x-y)%16) for x,y in product(range(16),repeat=2))
        self.assertEqual(set(out.values()),{2})
        self.assertTrue(set(product(range(0,16,2),repeat=2))<=out.keys())
        self.assertEqual(16**32*len(out)**48,2**464)
    def test_packing_pairs(self):
        out=[set() for _ in range(128)]
        for h in range(32):
            shift=h%16+64*(h//16)
            for d in (0,16,32,48):
                for sign in (-1,1):out[(shift+sign*d)%128].add(h)
        for k in range(16):
            self.assertTrue(all(out[k+16*j]<={k,k+16} for j in range(8)))
        self.assertEqual(sum(len(s)==2 for s in out),96)
    def test_determinant(self):
        p=5
        vec=list(product(range(p),repeat=2))
        for a,b in vec[1:]:
            ker=[(u,v) for u,v in vec if not (a*u+b*v)%p]
            for (x,y),(u,v) in product(ker,repeat=2):
                self.assertEqual((x*v-y*u)%p,0)
    def test_bad_interpolation(self):
        for p in (7,13):
            bad=[u for u in range(p) if (1-u-u)%p==0]
            self.assertEqual(bad,[(p+1)//2])
    def test_seed(self):
        self.assertLess(4*sum(F(2)**(16*k-2048+362) for k in range(1,93)),F(1,2**205))
        self.assertGreater(4*F(2)**(16*102-2048+414),F(1,2**205))
        self.assertGreaterEqual(data['cap_bits'],201)
    def test_budget(self):
        self.assertEqual(data['remaining']+19830000+1300000+49152,24950000)
        self.assertEqual(data['residual_grid_mean']-data['remaining'],378080)
        self.assertLess(data['selected']['millionths'],62500)
        self.assertLess(data['histogram']['millionths'],62500)
    def test_repair(self):
        v=json.loads((here/'repaired.json').read_text())
        self.assertEqual([r['bits'] for r in v],[174,173,150,171,170,173,172,171])
    def test_uniform_exponents(self):
        with localcontext() as ctx:
            ctx.prec=64
            for key in ('selected','histogram'):
                rows=data[key]['rows']
                self.assertEqual(len(rows),10)
                for row in rows:
                    self.assertEqual(len(row['bands']),19)
                    for recorded,expected in ledgers(row,data[key]['limit']):
                        self.assertEqual(recorded,expected)
if __name__=='__main__':unittest.main()
