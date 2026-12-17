import cmath, json, unittest
from decimal import Decimal as D, localcontext
from pathlib import Path
from itertools import product
from collections import Counter
from fractions import Fraction as F
import rank, mixing as m, joint, sparse

here=Path(__file__).resolve().parent
def saved(k):return json.loads((here/(k+'.json')).read_text())
def prob(v):return D(v.numerator)/D(v.denominator)
def ln_factor(s):
    def B(w):return (sum((s*w*i*i).exp() for i in range(-16,16))/32).ln()
    return 4*(D(2**32)/m.q).ln()+6*B(1)+18*B(2)
def roots(p):return [cmath.exp(2j*cmath.pi*t/p) for t in range(p)]
def char(p,X):
    w=roots(p)
    return [sum(w[t*x%p] for x in X)/len(X) for t in range(p)]
def normchar(p,X):return [abs(u)**2 for u in char(p,X)]
def avg(v):return sum(v)/len(v)
def digits(x):
    ds=[]
    for _ in range(7):
        y=(x+16)%32-16
        ds.append(y)
        x=(x-y)//32
    assert x==0
    return ds

class Images(unittest.TestCase):
    def test_variance_distinct_children(self):
        for p in [7,11,17,23]:
            a=normchar(p,[0,2,4])
            b=normchar(p,[0,1,5,7])
            z=[avg([a[t]*b[t*r%p] for t in range(1,p)]) for r in range(1,p)]
            A,B=avg(a[1:]),avg(b[1:])
            self.assertAlmostEqual(avg(z),A*B)
            self.assertLessEqual(max(z),min(A,B)+1e-14)
            self.assertLessEqual(avg([(v-A*B)**2 for v in z]),p/(p-1)**2*min(A,B))

    def test_gauss_all_characters(self):
        p,g=17,3
        w,u=roots(p),roots(p-1)
        for a,k in product(range(p),range(1,p-1)):
            x=sum(u[i*k%(p-1)]*w[a*pow(g,i,p)%p] for i in range(p-1))
            self.assertAlmostEqual(abs(x)**2,p if a else 0)

    def test_nonidentical_faces(self):
        p=11
        A=[[0,1],[1,3,4],[0,2,6],[1,2]]
        for r,s in product(range(1,p),repeat=2):
            C=[1,r,s,r*s]
            dist=Counter(sum(t*x for t,x in zip(C,v))%p for v in product(*A))
            f=[char(p,X) for X in A]
            l=sum(abs(sum(dist[x]*roots(p)[x*t%p] for x in dist))/sum(dist.values()) for t in range(1,p))
            bound=sum(abs(f[j][t]*f[j+1][t*r%p])**2 for j in [0,2] for t in range(1,p))/2
            self.assertLessEqual(l,bound+1e-12)
            self.assertLessEqual(p*max(dist.values())/sum(dist.values()),1+l+1e-12)

    def test_trace_scalar_exception(self):
        p=13
        v=Counter((i*j+2*j+4)%p for i,j in product(range(p),repeat=2))
        self.assertEqual(v[4],2*p-1)
        self.assertEqual(set(v[x] for x in range(p) if x!=4),{p-1})

    def test_aligned_output(self):
        for signs in product([-1,1],repeat=4):
            v=[s*sum((11+j)*32**e for e in range(6)) for j,s in enumerate(signs)]
            coeff=[0]*128
            for t in range(16):
                coeff[t]+=v[0]
                for j in (1,2,3):
                    coeff[t+16*j]+=v[j]
                    coeff[t+128-16*j]-=v[j]
            e=sum((1 if i%4==0 else 2)*sum(x*x for x in digits(z)) for i,z in enumerate(coeff))
            self.assertEqual(coeff.count(0),16)
            self.assertGreaterEqual(11*e,m.repeated()['P_lower'])

    def test_constant_endpoint(self):
        self.assertEqual(digits(16)[:2],[-16,1])
        self.assertEqual(max(sum(t*t for t in digits(z)) for z in range(-16,17)),257)
        self.assertEqual(sum(t*t for t in digits(-16)),256)

    def test_cutoffs(self):
        self.assertLess(384*m.lane(6,9),F(1,2**204))
        self.assertGreater(384*m.lane(5,9),F(1,2**200))
        self.assertGreater(m.lane(16,6),F(3,m.Q))
        self.assertLess(32*m.lane(16,6),F(1,2**112))
        self.assertEqual(m.arbitrary()['expected_P_ceiling'],1389697)

    def test_windows(self):
        data=saved('rank')
        fixed={k for i in range(4,60) for k in (43*i,2*i)}
        self.assertEqual(2048*len(set(range(4,32))-fixed)-768,32000)
        for row in data['cases']:
            r=row['A3']
            J={i//16 for i in range(r*512,(r+1)*512)}-fixed-set(range(4))-set(range(120,128))
            self.assertEqual(sorted(J),row['free_big'])

    def test_occupancy(self):
        data=saved('rank')
        spans=[divmod(16768+11*b,256) for b in data['example_blocks']]
        self.assertEqual(len({i for i,j in spans}),27)
        touched=[len({i for i,j in spans if set(range(j,j+11))&set(v['free_big'])}) for v in data['cases']]
        self.assertEqual(touched,data['example_touched'])
        self.assertTrue(all(t<=n for t,n in zip(touched,data['position_caps'])))

    def test_caps(self):
        for r,n in enumerate(saved('rank')['position_caps']):
            self.assertGreaterEqual(rank.count(r,n)['margin'],1536)
            if r>=4:self.assertLess(rank.count(r,n+1)['margin'],300)

    def test_obstructed_setup(self):
        known=set(range(32))
        self.assertFalse(set(range(512))-{j for h in known for j in range(16*h,16*h+16)})
        self.assertEqual(len(rank.target(0)),16)

    def test_anchor_exponents(self):
        with localcontext() as ctx:
            ctx.prec=65
            for v in saved('anchor')['tails']:
                n=v['images']+v['partial']
                t=D(v['theta_1e5'])/100000
                b=(t*(v['threshold']-896*n)-32*n*ln_factor(t))/D(2).ln()
                self.assertEqual(int(b),v['uniform_raw_bits'])

    def test_sparse_budget(self):
        for v in saved('sparse')['deterministic']:
            energy=49152+v['active']*9*224*1540+v['positions']*448*256
            self.assertLessEqual(energy,24200000)
            self.assertGreater(energy+448*256,24200000)
        self.assertEqual(24950000-11000000-1300000-49152-1250000,saved('anchor')['residual'])

    def test_marginal_exponents(self):
        with localcontext() as ctx:
            ctx.prec=65
            for v in saved('sparse')['groups']:
                k,c,t=v['active'],v['groups'],D(v['i'])/10**6
                u=v['limit']-12349152-k*(344960+8*896)
                bits=(u*t-D(256*k)/c*ln_factor(c*t))/D(2).ln()-1
                self.assertEqual(int(bits),v['uniform_bits'])

    def test_joint_exponents(self):
        with localcontext() as ctx:
            ctx.prec=60
            for rec in saved('joint'):
                c=rec['groups']
                for key,n in [('main',12),('fallback',11)]:
                    u=rec['threshold']-344960*(12-n)-9805824-86016-896*n
                    for v in rec[key]:
                        r=v['r']
                        a=D(r-1)/r
                        t=D(v['i'])*a/10**6
                        loss=512*a*prob(joint.anchor(v['b'],v['i'])).ln()
                        loss+=D(3072)/c*ln_factor(c*t)+D(32*n)/r*ln_factor(r*t)
                        k=(t*u-loss-D(5).ln()/r)/D(2).ln()-a+112*a*(12-n)
                        self.assertEqual(int(k),v['uniform_bits'])

    def test_joint_union(self):
        for v in saved('joint'):
            self.assertLess(v['millionths_of_170'],10**6)
            self.assertLessEqual(v['threshold']+v['high']+49152,24950000)
            self.assertGreaterEqual(v['joint_bits'],172)
            self.assertEqual(len(v['main']),19)

if __name__=='__main__':unittest.main()
