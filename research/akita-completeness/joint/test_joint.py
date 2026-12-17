import unittest
from collections import Counter
from decimal import Decimal as D,localcontext
from fractions import Fraction as F
from itertools import product
from math import comb,pi,sin,factorial
from pathlib import Path
import json
import admission as a
import support as s
import rows
import tails as t

HERE=Path(__file__).resolve().parent

def valuation(mask):
    n=0
    while mask and mask.bit_count()%2==0:
        q=0
        while mask:
            q^=mask
            mask>>=1
        mask=q>>1
        n+=1
    return n

def rotate(x,n,k):
    return ((x<<k)|(x>>(n-k)))%2**n

def conv(x,d,n):
    y=0
    for j in range(n):
        if d>>j&1:y^=rotate(x,n,j)
    return y


class Structural(unittest.TestCase):
    def test_enum_by_long_division(self):
        for n in [2,4,8,16]:
            exact=[Counter() for _ in range(n)]
            for i in range(1,1<<n):
                exact[valuation(i)][i.bit_count()]+=1
            for m,row in enumerate(exact):
                self.assertEqual(row,s.enum(n,m))

    def test_shell_counts(self):
        for m,d in s.E.items():
            self.assertEqual(sum(d.values()),2**(127-m))
        for k in range(1,129):
            self.assertEqual(sum(d.get(k,0) for d in s.E.values()),comb(128,k))

    def test_translate_fibers(self):
        n=8
        for weight in [1,3,5,7]:
            masks=[i for i in range(2**n) if i.bit_count()==weight]
            peak=max(Counter((v>>4)^(v&15) for v in masks).values())
            for d in range(1,2**n):
                m=valuation(d)
                for shift in (0,1,13):
                    hits=Counter(conv(x^shift,d,n) for x in masks)
                    self.assertLessEqual(max(hits.values()),min(2**m,peak*2**max(m-4,0)))
                    for y in hits:
                        self.assertTrue((y and valuation(y)==m) if shift.bit_count()%2==0
                                        else (not y or valuation(y)>m))

    def test_rotations(self):
        for n in [8,16]:
            for d in range(1,2**n):
                if d.bit_count()>4:continue
                orbit={rotate(d,n,k) for k in range(n)}
                self.assertGreaterEqual(len(orbit),n//4)
                self.assertEqual({valuation(x) for x in orbit},{valuation(d)})

    def test_pair_vanishes_or_expands(self):
        for x,y in product(range(32),repeat=2):
            v=[(x+y)%32,(x-y)%32]
            if any(c and c%2==0 for c in v):continue
            self.assertLessEqual(x%2+y%2,sum(c%2 for c in v))
            if x%2+y%2==0:
                self.assertIn((x,y),[(0,0),(16,16)])

    def test_even_sums(self):
        alpha=[0.]+[1/(341*sin(pi*i/32)**2) for i in range(1,32)]
        self.assertAlmostEqual(sum(alpha),1)
        law=alpha
        for c in (4,12):
            law=[sum(law[i]*alpha[(k-i)%32] for i in range(32)) for k in range(32)]
            self.assertLess(law[16],c/341)

    def test_conditional_not_marginal(self):
        law=Counter((x,-x%32) for x in range(32))
        self.assertEqual(len({x for x,y in law}),32)
        self.assertEqual(len({y for x,y in law}),32)
        self.assertEqual({(x+y)%32 for x,y in law},{0})

    def test_nested_exceptions(self):
        for e in range(3):
            v=s.bounds(3,e,4)
            for b in range(8,249,4):
                u=s.bounds(3,e,b)
                self.assertTrue(all(u[m]<=v[m] for m in v))
                for m,d in s.stats(3,e).items():
                    self.assertTrue(all(k*2**(b+6)<=2**den for w,(k,den) in d.items() if w<u[m]))
                v=u


class Arithmetic(unittest.TestCase):
    def test_hinge_chord(self):
        for x in range(-40,41):
            def g(b):return max(0,x+b)**3+max(0,x-b)**3
            for b in range(17):
                self.assertLessEqual(g(b)*256,(256-b*b)*g(0)+b*b*g(16))

    def test_hinge_convex(self):
        for q,h in [(496,430),(529,466)]:
            table=a.hinge(q,h)
            for x,y,z in zip(table,table[1:],table[2:]):
                self.assertTrue(2*x<=y and z+4*x>=4*y)

    def test_bernoulli_smoothing(self):
        for p,q in product([F(0),F(2,7),F(4,7),F(1)],repeat=2):
            def cost(u,v):return u*(1-v)+v*(1-u)+5*u*v
            self.assertLessEqual(cost(p,q),cost((p+q)/2,(p+q)/2))

    def test_activation_by_direct_walk(self):
        grid=512
        states={0:1}
        for _ in range(a.N):
            new=Counter()
            for i,c in states.items():
                new[i]+=c*14
                new[i+16]+=c
                new[i-16]+=c
            states=new
        actual=F(sum(max(0,i-430)**3*c for i,c in states.items()),16**a.N*66**3)
        self.assertEqual(a.up(actual),a.tail_mass(grid,496,430))

    def test_cylinder_mass(self):
        base=Counter()
        for n,k,f in a.cylinders(128,31,2**98):
            for forced,optional in product([0,len(f)],[0,n]):
                self.assertLessEqual(126*(forced+F(k,n)*optional),
                    31*(forced+optional)+95*len(f)+max(0,126*k-31*n))
            base[95*len(f)+max(0,126*k-31*n)]+=comb(n,k)
        d={0:1}
        for _ in range(12):
            e=Counter()
            for i,x in d.items():
                for j,y in base.items():e[min(a.CUT+1,i+j)]+=x*y
            d=e
        self.assertEqual(sum(d.values()),2**1176)
        self.assertEqual(d.pop(a.CUT+1),2**1176-sum(a.mixture().values()))
        self.assertEqual(d,a.mixture())

    def test_joint_decimal_mgf(self):
        item=json.loads((HERE/'tails.json').read_text())['moments']['3-0-22200000-2']
        with localcontext() as ctx:
            ctx.prec=60
            dec=lambda v:D(v.numerator)/D(v.denominator)
            mean=D('85.5')
            mu=lambda k:sum((j*j-mean)**k for j in range(-16,16))/32
            v=416*mu(2)
            mom=[1,0,v,800*mu(3),3*v*v+1568*(mu(4)-3*mu(2)**2)]
            mass=D(512)/2**248
            for b,u,x,_ in item['bands']:
                err=list(map(max,zip(*(t.errors(3,i,b,0) for i in range(3)))))
                tt=D(u)/10**6
                vals=[D(1)]+[mom[j]+dec(err[j-1])*38192**j for j in range(1,5)]
                pol=lambda w:sum(w**j/factorial(j) for j in range(4))
                z=tt*38192
                mg=sum(vals[j]*tt**j/factorial(j) for j in range(4))+(z.exp()-pol(z))*vals[4]/D(38192)**4
                mean_exp=lambda k:sum((2*tt*k*j*j).exp() for j in range(-16,16))/32
                dens=D(2**32)/t.Q
                cost=(mg**512*dens**32768*(dens**4*mean_exp(1)**6*mean_exp(2)**18)**1536
                      *(-tt*(22200000-9805824-86016)).exp())
                cost=min(D(1),cost)
                self.assertLessEqual(cost,D(2)**(-x))
                mass+=min(1,D(512)/2**(b-4))*cost
            self.assertLess(mass*26*D('1.009'),D(2)**(-203))

    def test_local_rows(self):
        d=rows.report()
        self.assertEqual(d['unexposed'],[544,512]+[960]*8)
        self.assertGreaterEqual(d['rows'][7]['ideal_bits'],208)
        self.assertGreaterEqual(d['rows'][3]['ideal_bits'],306)


if __name__=='__main__':unittest.main()
