import json,unittest
from decimal import Decimal as D,localcontext
from itertools import product
from pathlib import Path
from fractions import Fraction as F
from math import exp,ceil,factorial
from collections import Counter
from functools import lru_cache
import certificate as c
import response as r
here=Path(__file__).resolve().parent
data=json.loads((here/'bounds.json').read_text())
full=json.loads((here/'response.json').read_text())
def dig(z):
    v=[]
    for i in range(7):
        d=(z+16)%32-16
        v.append(d)
        z=(z-d)//32
    assert z==0
    return v
def val(x):return D(x.numerator)/D(x.denominator)
@lru_cache(None)
def dm(n,t):
    def B(w):return sum((w*t*(D(i**2)-D('85.5'))).exp() for i in range(-16,16))/32
    return (D(2**32)/c.q)**(128*n)*B(1)**(192*n)*B(2)**(576*n)
@lru_cache(None)
def dcap(n):
    _,k,b,i,g=c.PARAM[n]
    u=D(i)/10**6
    return (dm(n,u)+dm(n,-u))*factorial(k)/(g*u)**k+D(2)**(-b)*(D(n*224*1023)/g)**k
def dc(n,t):
    _,k,b,i,g=c.PARAM[n]
    y=t*n*224*1023
    e=y.exp() if y<=k else (k+1)*y**k/factorial(k)
    return dm(n,t)+dm(n,-t)+e*D(2)**(-b)+(g*t).exp()*dcap(n)
class Trio(unittest.TestCase):
    def test_axis_address(self):
        for g in full['groups']:
            a,b=g['pair']
            seed={512*i+j for i in (a,b) for j in range(512)}
            self.assertEqual(seed,set(range(1024*(a//2),1024*(a//2+1))))
            self.assertEqual(g['blocked'],[i for i in range(162,226) if i%10==a//2])
    def test_positions(self):
        self.assertEqual([(3312+8*i)//512 for i in range(160,230)],[8]*2+[9]*64+[10]*4)
        self.assertEqual({(3312+i)%512 for i in range(8*160,8*162)},set(range(496,512)))
        self.assertEqual({(3312+i)%512 for i in range(8*226,8*230)},set(range(32)))
    def test_coverage(self):
        blocked=[set(g['blocked']+g['reserve']) for g in full['groups']]
        self.assertEqual(sum(map(len,blocked)),32)
        self.assertEqual(len(set.union(*blocked)),32)
        cover=Counter()
        for j in range(512):
            views=[16 for xs in blocked if 162+j//8 not in xs]+[28]
            views.extend(2 for i in range(4) if i!=j//128)
            cover[sum(views)]+=1
            self.assertEqual(sum(F(w,sum(views)) for w in views),1)
        self.assertEqual(cover,{82:256,98:256})
    def test_affine_negative_control(self):
        for g in range(4):
            observed=range(2*g*512,(2*g+2)*512)
            self.assertTrue(set(observed).issuperset({1024*g+j for j in c.window(g,16)}))
    def test_shifted_collision(self):
        p=7
        sources=list(product(range(3),repeat=3))
        l2=F()
        for key in product(range(p),repeat=3):
            values=[(sum(a*b for a,b in zip(key,x))+key[0]*key[1])%p for x in sources]
            cnt=Counter(values)
            l2+=sum((F(cnt[i],len(sources))-F(1,p))**2 for i in range(p))
        self.assertEqual(l2/p**3,F(p-1,p*len(sources)))
    def test_short_projections(self):
        unit=983270775
        self.assertEqual((unit*unit+1)%c.q,0)
        self.assertTrue(all((i+unit*j)%c.q for i in range(-32,33) for j in range(-32,33) if i or j))
    def test_shift_dependence_control(self):
        p=7
        xs=[(k*x-k*x)%p for k,x in product(range(p),repeat=2)]
        self.assertEqual(len(set(xs)),1)
    def test_chi_square_projection(self):
        p=5
        X=[(0,2),(1,1),(2,2),(1,2)]
        def sq(space,xs):
            counts=Counter(xs)
            return sum(F(space*m*m,len(xs)**2) for m in counts.values())-1
        tot=F()
        for a,b in product(range(p),repeat=2):
            if a or b:tot+=sq(p,[(a*x+b*y)%p for x,y in X])
        self.assertEqual(tot,(p-1)*sq(p*p,X))
    def test_scalar_mean(self):
        for q in (37,127,1025,5061):
            self.assertEqual(r.scalar_mean(q),F(sum(sum(i*i for i in dig(z)) for z in range(-(q//2),q//2+1)),q))
        self.assertEqual(ceil(81*224*r.scalar_mean(c.q)),9335089)
    def test_real_caps(self):
        with localcontext() as ctx:
            ctx.prec=70
            for n in (2,4,8):
                self.assertGreaterEqual(val(c.cap(n)),dcap(n))
                self.assertEqual(int(-dcap(n).ln()/D(2).ln()),data['caps'][str(n)]['tail_bits'])
    def test_taylor_majorant(self):
        for k in (2,4,6,12):
            for j in range(-36,25):
                x=j/4
                poly=sum(x**i/factorial(i) for i in range(k+1))
                self.assertGreaterEqual(poly,0)
                self.assertLessEqual(exp(x),poly+exp(6)*(x/6)**k+1e-12)
    def test_full_moments(self):
        with localcontext() as ctx:
            ctx.prec=64
            for rec in full['classes']:
                h=rec['strong']
                d=98 if h else 92
                a=d-16
                for b in rec['bands']:
                    i=b['tilt']
                    j=ceil(F(i*a,d))
                    t=D(a*i)/10**8
                    v=t*100/16
                    p9=(D(513)/512)**32*dm(1,t*100/8)
                    p8=((D(9)/8)**16*dm(1,t*200/28).sqrt())**h
                    density=D('1.001')
                    images=6*dm(2,v).ln()+4*dc(2,v).ln()
                    response=256*(a*val(r.anchor(b['band'],i)).ln()+d*val(r.anchor(b['band'],j)).ln())
                    logbound=(response+16*images+8*(p9*density).ln()+28*(p8*density).ln())/100
                    logbound+=dm(4,t).ln()+4*density.ln()
                    logbound-=t*(14200000-9805824-(25+h)*115808-(2-h)*344960)
                    self.assertEqual(int(-logbound/D(2).ln()),b['uniform_bits'])
    def test_probability_transfer(self):
        bound=c.transfer(c.pow2(-220)+4*c.DENS*c.cap(2))
        for rec in full['classes']:
            prev=0
            for item in rec['bands']:
                b=item['band']
                m=F(1,2**prev)
                if b>0:prev=b
                else:m=min(m,r.p.challenge_mass(-b))
                e=(9*item['uniform_bits']-6)//10+rec['endpoint_bits']
                bound+=m*F(4096*1009,1000*2**e)
        self.assertEqual(c.bits(bound),175)
        self.assertLess(bound,F(22,1000*2**170))
    def test_energy_ledger(self):
        self.assertEqual(full['leftover']+full['threshold']+1300000+49152,24950000)
        self.assertEqual(full['leftover']-full['uniform_reference_mean_9_rows'],65759)
        self.assertGreater(full['uniform_reference_mean_11_rows'],11350848)
    def test_full_centered_grid(self):
        period=32**6
        for w in [-16*(period-1)//31,-1,0,1,15*(period-1)//31]:
            xs=[w+j*period for j in range(-4,5) if -(2**31)<=w+j*period<2**31]
            self.assertEqual(sorted(dig(x)[6]**2 for x in xs),[0,1,1,4])
            self.assertEqual(len({tuple(dig(x)[:6]) for x in xs}),1)
    def test_reference_lower(self):
        from residual import report
        b=report()
        self.assertGreater(b['lower_per_billion'],10**9/2**15)
        self.assertEqual(b['threshold'],full['leftover'])
    def test_conditional_sensitivity(self):
        import combined
        rows=combined.report()
        self.assertEqual([v['exhaustion_bits'] for v in rows],[172,171,170,155,173,172])
        self.assertLess(rows[2]['millionths_of_target'],1000000)
        self.assertGreater(rows[3]['millionths_of_target'],1000000)
    def test_conditional_reference(self):
        from combined import reference
        with localcontext() as ctx:
            ctx.prec=60
            for s in [F(1,10000),F(3,10000)]:
                t=val(s)
                a=dm(81,t)
                for w,n in [(1,32*81),(2,96*81)]:
                    a*=(sum((t*w*(i*i-D('1.5'))).exp() for i in [0,1,1,2])/4)**n
                self.assertTrue(a<=val(reference(s))<=a*(1+D('1e-15')))
    def test_outward_root(self):
        for n in (2,17,100):
            for a in [F(1,3),F(2**84),F(1,2**144),F(97,101)]:
                self.assertGreaterEqual(c.root(a,n)**n,a)
                self.assertLess(c.root(a,n)**n,(1+F(1,2**85))*a)
if __name__=='__main__':unittest.main()
