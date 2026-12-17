from collections import Counter
from fractions import Fraction as F
from itertools import combinations,product
from math import comb,sin,pi,exp,log
from pathlib import Path
from decimal import Decimal as D,localcontext
import json
import unittest
import packed
import strata as s
import spectrum
import copylaw
import check
import tails as t
import small

def rotation(x,i,n):
    return ((x<<i)|(x>>(n-i)))%(1<<n)

def valuation(x):
    m=0
    while x and x.bit_count()%2==0:
        q=0
        while x:
            q^=x
            x>>=1
        x=q>>1
        m+=1
    return m

def binary_rank(columns):
    piv={}
    for col in columns:
        while col:
            p=col.bit_length()
            if p not in piv:
                piv[p]=col
                break
            col^=piv[p]
    return len(piv)

def ring(a,b,q):
    n=len(a)
    return tuple(sum((1 if j<=i else -1)*a[j]*b[(i-j)%n] for j in range(n))%q
        for i in range(n))

def add(a,b,q):
    return tuple((x+y)%q for x,y in zip(a,b))

class Packing(unittest.TestCase):
    def test_exact_valuation_lanes(self):
        for x in range(1,256):self.assertEqual(packed.valuation(x),valuation(x))
        joint=Counter()
        for x in range(1,65536):
            if any((x>>(i+2*j))&(x>>(i+16-2*j))&1 for i in (0,1) for j in (1,2,3)):continue
            w=sum((1 if i%8 in (0,1) else 2) for i in range(16) if x>>i&1)
            joint[valuation(x),w]+=1
        for m in range(16):
            a,r=divmod(m,2)
            chk=Counter()
            for h,num in packed.enum(2,r).items():
                d={0:1}
                for i in range(2): d=packed.convolve(d,packed.packets(a)[int(i<h)])
                for w,c in d.items():chk[w]+=c*num
            self.assertEqual(chk,Counter({w:c for (v,w),c in joint.items() if v==m}))

    def test_pack_inventory(self):
        self.assertEqual(sum(sum(r.values()) for r in packed.pack.values()),2**32*3**48-1)
        self.assertTrue(all(not packed.pack[m] for m in range(96,128)))
        self.assertEqual(sum(c for p in packed.pack.values() for w,c in p.items() if w==1),32)

    def test_sign_rank(self):
        for mask in range(1,256):
            k=8-valuation(mask)
            matrix=[rotation(mask,j,8) for j in range(8)]
            for inds in combinations(range(8),3):
                cols=[matrix[j] for j in inds]
                for z in (0,1,3,17,51,92,213,255):
                    rank=binary_rank([v&~z for v in cols])
                    self.assertGreaterEqual(rank,(3*k+7)//8-z.bit_count()*k//8)

    def test_mod_four_kernel(self):
        a=list(product(range(4),repeat=4))
        for x in a:
            d=sum((j%2)<<i for i,j in enumerate(x))
            if not d:continue
            cnt=Counter(ring(x,y,4) for y in a)
            self.assertEqual(set(cnt.values()),{2**valuation(d)})
            for y in a:
                if not any(ring(x,y,4)):self.assertTrue(all(j%2==0 for j in y))

    def test_mod_sixteen_lift(self):
        el=list(product(range(16),repeat=2))
        for y in el:
            if not any(z%2 for z in y):continue
            for x in el:
                if not any(ring(x,y,16)):self.assertTrue(all(j%8==0 for j in x))

    def test_spectrum_even_power(self):
        for n,k in [(4,1),(4,2),(4,3)]:
            shell=[x for x in product((0,1,3),repeat=n) if sum(bool(y) for y in x)==k]
            pairs=Counter(add(x,y,4) for x in shell for y in shell)
            self.assertEqual(sum(x*x for x in pairs.values()),spectrum.peak(4,n,k,0)*2**(4*k))

    def test_odd_coordinates_need_not_kill(self):
        n,k=4,1
        shell=[x for x in product((0,1,3),repeat=n) if sum(bool(y) for y in x)==k]
        self.assertEqual(sum(1j**x[0] for x in shell)/len(shell),.75)

    def test_atom_count(self):
        self.assertEqual(sum(spectrum.spectrum().values()),4**128)
        self.assertTrue(2**98<=comb(128,31)<2**99)
        self.assertTrue(219< -log(float(spectrum.peak(8)),2)<220)
        self.assertLess(copylaw.parity(7),F(1,2**110))

class Moments(unittest.TestCase):
    def test_convolution_frequencies(self):
        v=[0]+[1/(341*sin(pi*i/32)**2) for i in range(1,32)]
        d=[1]+[0]*31
        for k in range(1,5):
            d=[sum(v[i]*d[(j-i)%32] for i in range(32)) for j in range(32)]
            groups=[sum(d[2**b::2**(b+1)]) for b in range(5)]+[d[0]]
            for value,q in zip(s.frequencies(k),groups):self.assertAlmostEqual(float(value),q,places=13)
            self.assertEqual(sum(s.frequencies(k)),1)

    def test_partition_multiplicities(self):
        self.assertEqual([len(list(s.partitions(k))) for k in (1,2,3,4)],[1,2,5,15])
        self.assertEqual(Counter(tuple(sorted(v)) for v in s.partitions(4)),
                      Counter({(1,1,1,1):1,(1,1,2):6,(2,2):3,(1,3):4,(4,):1}))

    def test_small_scalar_parity(self):
        for x,y in product(range(-2,3),repeat=2):
            if abs(x+y)==3 or abs(x-y)==3:
                self.assertEqual((abs(x)+abs(y))%2,1)
                self.assertEqual(sorted([abs(x+y),abs(x-y)]),[1,3])

    def test_exponential_grid(self):
        with localcontext() as ctx:
            ctx.prec=70
            u=D(9)/1000
            q=sum((u*k*k).exp() for k in range(-16,16,4))/8
            ratio=q**512*(-u*17800000/224).exp()
            self.assertLess(ratio,D(2)**-214)
            self.assertGreater(ratio,D(2)**-215)
            self.assertEqual(small.low()['uniform_bits'],214)

    def test_high_plane(self):
        for r in [1,2]:
            tr=4*512*128*31*r*r
            op=4*31**2*r*r
            w=((21.25*(tr+2*(tr*op*155)**.5+2*op*155))**.5+(16384*op)**.5)**2
            self.assertLess(w,small.high(r))
            self.assertLess(((17800000**.5+w**.5)/32)**2,small.charge(17800000,small.high(r)))

    def test_two_source_band_cost(self):
        data=json.loads(Path(__file__).with_name('bounds.json').read_text())['bands']['2-22200000']
        with localcontext() as ctx:
            ctx.prec=60
            mass=D(2)**-232
            last=0
            for b,_,k,_ in data['bands']:
                cost=min(D(1),D(2)**((D(6)-9*k)/10))
                mass+=cost*D(2)**(-last)
                last=b
            self.assertLess(mass*D('1.009')*26,D(2)**-209)

    def test_negative_control(self):
        without=check.certificate(2,22200000,2,sg=False,detail=False)
        self.assertLess(without['ideal_bits_26'],170)
        self.assertGreater(check.certificate(2,22200000,2,detail=False)['ideal_bits_26'],200)

    def test_one_row_direct_energy(self):
        results=small.examples()['rows']
        self.assertIsNone(results[0]['missing'])
        self.assertEqual(results[0]['total'],21788674)
        with self.assertRaises(AssertionError):small.row_case(2,17800000,small.high(2),200)

class SupportOnly(unittest.TestCase):
    def test_signed_vertex_profiles(self):
        for a,b in product([-8,8],repeat=2):
            self.assertEqual(sorted((abs(a+b),abs(a-b))),[0,16])
        for a,b in product(range(-8,9),repeat=2):
            for t0 in range(-16,17):
                for c,d in product([-1,0,1],repeat=2):
                    def f(x,y):return max(0,c*(x+y)+d*(x-y)-t0)
                    self.assertLessEqual(f(a,b),max(f(x,y) for x,y in product([-8,8],repeat=2)))

    def test_forced_position_exchange(self):
        import support_only as so
        for x,y in product((0,8,16),repeat=2):
            if x>y:continue
            for h in range(-24,25):
                self.assertLessEqual(max(0,x-h)+max(0,-x-h),max(0,y-h)+max(0,-y-h))
        law=so.maximal()
        self.assertEqual(sum(law.values()),2**129)
        self.assertEqual(sum(j*c for j,c in law.items()),0)
        for z in [2,3]:
            actual=sum(c*z**(62+j//8) for j,c in law.items())
            direct=0
            for n,k,f in so.cylinders(128,31,2**98):
                values=([16]*(48-len(f))+[8]*32+[0]*48)[:n]
                dp=[1]+[0]*k
                for v in values:
                    factor=z**(2+v//8)+z**(2-v//8)
                    for i in range(k,0,-1):dp[i]+=dp[i-1]*factor
                direct+=dp[k]*(1+z**4)**len(f)
            self.assertEqual(actual,direct)

    def test_threshold_boundary(self):
        import support_only as so
        d=so.report()
        self.assertLessEqual(102*d[3]['position_ppb'],598000000)
        self.assertLessEqual(d[3]['energy_at_joint_limit'],24200000)
        self.assertGreater(d[3]['energy_at_joint_limit']+114688,24200000)
        self.assertLessEqual(512*d[2]['position_ppb'],108000000)
        self.assertGreater(165*d[3]['position_ppb'],960637000)

    def test_saved_histories(self):
        import reached
        cases=[(reached.audit.read('reachability/coins.json'),12,12,1),(reached.occupied.tape()[0],350,267,3)]
        for tape,size,width,depth in cases:
            _,_,raw,_=reached.audit.replay(tape)
            active=[i for i in range(5904) if any(raw[128*i:128*(i+1)])]
            col=Counter(i%512 for i in active)
            self.assertEqual(len({i//512 for i in active}),12)
            self.assertEqual((len(active),len(col),max(col.values())),(size,width,depth))

if __name__=='__main__':unittest.main()
