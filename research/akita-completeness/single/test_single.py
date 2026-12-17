import unittest
from collections import Counter
from decimal import Decimal as D, localcontext
from itertools import combinations,product
from math import comb,pi,sin,cos,exp
from fractions import Fraction as F
from random import Random
from pathlib import Path
import json
import admission as a
import proof as p
import fixtures as f

def shift(a,k,n):
    return {(x+k)%n for x in a}

def legal_sets(n,k):
    for sites in combinations(range(n),k):
        for choices in product([0,n],repeat=k):
            yield {j+s for j,s in zip(sites,choices)}

def gap(A,j,n):
    return len(A-shift(A,j,2*n))

def phi(k):
    return 1 if k%32==0 else 0 if k%2==0 else 1/abs(16*sin(k*pi/32))

def direct_joint(c,rot,r,s):
    x=[r*c[j]+s*c[(j-rot)%128]*(1 if j>=rot else -1) for j in range(128)]
    v=1
    for j in range(16):
        v*=phi(x[j])*phi(x[j+64])
        for k in (16,32,48):
            v*=phi(x[j+k]+x[j+128-k])*phi(x[j+k]-x[j+128-k])
    return v

class Single(unittest.TestCase):
    def test_conditional_parity(self):
        for c in [(1,1,1,0),(1,0,0,0),(1,-1,0,1)]:
            mass=Counter()
            for x,y,z,w in product(range(16),repeat=4):
                v=[x+y,x-y,z,w]
                out=tuple((sum(c[i]*v[(j-i)%4]*(1 if j>=i else -1) for i in range(4))+j)%16 for j in range(4))
                mass[out]+=1
            q=Counter(tuple(i%2 for i in s) for s in mass)
            self.assertEqual(set(q.values()),{8**4})
            self.assertEqual(set(mass.values()),{2})

    def test_proxy_for_both_parities(self):
        for z in range(-16,16):
            self.assertLessEqual(z*z,max(z%16,16-z%16)**2)
        self.assertEqual([sum(max(j,16-j)**2 for j in range(k,16,2))//8 for k in (0,1)],[150,149])

    def test_aligned_frequency_weight(self):
        alpha=lambda t:1/(341*sin(t*pi/32)**2)
        result=sum(alpha(i)*alpha(j) for i,j in product(range(1,32,2),repeat=2) if (i-j)%16==0)
        self.assertAlmostEqual(result,float(p.frequency_mass()),places=13)

    def test_odd_even_pair(self):
        for x,y in product(range(1,32,2),range(2,32,2)):
            if y==16:continue
            self.assertLess(phi(x+y)*phi(x-y),float(p.rho**3))
        self.assertEqual(phi(16+16)*phi(16-16),1)

    def test_two_site_character(self):
        rng=Random(1617)
        for A in [set(range(31)),{(5*j)%256 for j in range(31)},
                  {4*j for j in range(31)},set(rng.sample(range(128),31))]:
            c=[int(j in A)-int(j+128 in A) for j in range(128)]
            for rot in range(1,128):
                for r,s in [(1,1),(1,31),(1,15),(3,13),(5,3),(1,17),(21,11)]:
                    g=gap(A,rot+(128 if (r-s)%16==0 else 0),128) if (r+s)%16==0 or (r-s)%16==0 else 31
                    self.assertLessEqual(direct_joint(c,rot,r,s),float(p.rho)**(2*g)*(1+1e-10))

    def test_antipodal_sumset(self):
        sets=[s for n in range(1,5) for s in legal_sets(4,n)]
        for A,B in product(sets,repeat=2):
            C={(x+y)%8 for x in A for y in B}
            if C.isdisjoint(shift(C,4,8)):
                self.assertGreaterEqual(len(C),len(A)+len(B)-1)
        self.assertEqual({(x+y)%8 for x,y in product([0,4],repeat=2)},{0,4})

    def test_run_encoding(self):
        n=8
        for k in [3,5,7]:
            counts=Counter()
            for A in legal_sets(n,k):
                counts[min(gap(A,i,n) for i in range(1,2*n) if i!=n)]+=1
                self.assertNotIn(0,counts)
            for g,c in counts.items():
                self.assertLessEqual(c,(2*n-2)*comb(n,g)*2**g*comb(k-1,g-1))

    def test_shift_histogram(self):
        for A in [set(range(31)),{(i*3)%256 for i in range(31)},{4*j for j in range(31)}]:
            hist=Counter(gap(A,i,128) for i in range(1,256) if i!=128)
            for k in range(1,17):
                self.assertLessEqual(sum(v for i,v in hist.items() if i<=k),p.bins(k))

    def test_cap_pointwise(self):
        for x in [3.4,4.5,5.4,6.8]:
            for j in range(-510,1001):
                y=j/1000
                b=1+x*y+(exp(.48*x)-1-.48*x)*y*y/.48**2
                rem=exp(x*.48-1)*x/(100-x)*exp(100*(y-.48))
                self.assertLessEqual(exp(x*y),b+rem+1e-12)

    def test_proxy_mgf(self):
        with localcontext() as ctx:
            ctx.prec=74
            def A(w,k):
                return sum((D(100*w*max(j,16-j)**2)/38192).exp() for j in range(k,16,2))/8
            result=max(A(1,k) for k in (0,1))**32*max(A(2,k) for k in (0,1))**96
            result*=(-D(48)-D(100*19152)/38192).exp()
            q=p.mod16()
            self.assertLess(result,D(q.numerator)/q.denominator)
            self.assertLess(float(q),.00623)

    def test_signed_product(self):
        rng=Random(260)
        for z in range(4):
            x,y=([rng.randint(-32,32) for _ in range(128)] for _ in (0,1))
            v=f.product([f.polynomial(x)],[f.polynomial(y[::-1])])
            expected=[sum(x[(j+s)%128]*y[j]*(1 if j+s<128 else -1) for j in range(128)) for s in range(128)]
            self.assertEqual(v,expected)

    def test_restriction_of_variance(self):
        n=6
        k=3
        rng=Random(2)
        M=[[rng.randrange(-4,5) for _ in range(n)] for _ in range(n)]
        B=[[M[i][j]+M[j][i] if i!=j else 0 for j in range(n)] for i in range(n)]
        vals=[]
        for S in combinations(range(n),k):
            for v in product([-1,1],repeat=k):
                vals.append(sum(x*y*B[i][j] for i,x in zip(S,v) for j,y in zip(S,v)))
        raw=F(2*k*(k-1),n*(n-1))*sum(x*x for r in B for x in r)
        self.assertEqual(sum(vals),0)
        self.assertEqual(F(sum(x*x for x in vals),len(vals)),raw)
        subset=vals[1::3]
        mu=F(sum(subset),len(subset))
        self.assertLessEqual(sum((x-mu)**2 for x in subset),raw*len(vals))

    def test_matched_energy(self):
        d=json.loads((p.ROOT/'single/fixtures.json').read_text())
        x,y=d['synthetic_spread'],d['synthetic_aligned']
        self.assertEqual(x['energy'],y['energy'])
        self.assertTrue(x['passes'])
        self.assertFalse(y['passes'])
        self.assertFalse(d['replayed_projection']['passes'])

    def test_mixed_positions(self):
        import mixed
        m=mixed.report()
        self.assertEqual(m['maximum_excess_each'],38192)
        self.assertEqual(min(r['ideal_bits'] for r in m['mixed']),176)
        self.assertEqual(m['joint_bits'],173)

    def test_limits(self):
        self.assertGreater(a.report()['combined_bits'],170)
        self.assertFalse(a.admission(30_141_300,0)['passes'])
        self.assertTrue(a.admission(24_950_000,20_500_000**2)['passes'])

if __name__=='__main__':unittest.main(verbosity=2)
