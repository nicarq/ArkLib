from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, cos, sin, pi, factorial
from pathlib import Path
import json
import sys
import unittest

import law
import tail
import distances
sys.path.insert(0,str(tail.ROOT/'witness'))
from prefix import pack, mul


class ExactSelection(unittest.TestCase):
    def test_colex_every_initial_segment(self):
        for n in range(1,9):
            v=tuple((3*i+2)%5-2 for i in range(n))
            for w in range(1,min(4,n)+1):
                by_rank=sorted(combinations(range(n),w),key=lambda k:tuple(reversed(k)))
                brute=Counter()
                for t,idx in enumerate(by_rank,1):
                    brute.update(sum(a*v[j] for a,j in zip(s,idx))
                                 for s in product([1,-1],repeat=w))
                    self.assertEqual(law.row_law(v,w,t), brute)

    def test_boundary_and_carry(self):
        for z in range(-5952,5953):
            r,h=law.split(z)
            self.assertTrue(-16<=r<16)
            self.assertEqual(r+32*h,z)
            self.assertEqual(-16<=h<16,-528<=z<=495)

    def test_fixed_weight_sign_convolution(self):
        p=law.scalar_law([(1,)*128]*12,0)
        self.assertEqual(p,Counter({2*k-372:comb(372,k)*2**(98*12) for k in range(373)}))

    def test_unfiltered_deterministic_parity(self):
        d=law.digit_law([(1,)*128]+[(0,)*128]*11,37)
        self.assertTrue(all(z[0]%2 for z in d))
        self.assertEqual(len({z[0] for z in d}),16)

    def test_selection_exact_small_experiment(self):
        for trials in range(1,5):
            for counts in [(1,2),(2,3),(1,4),(0,0)]:
                n,p=counts
                seen=list(product(range(5),repeat=trials))
                good=sum(next((x<n for x in row if x<p),False) for row in seen)
                self.assertEqual(F(good,len(seen)),law.first_hits(trials,F(n,5),F(p,5)))
                self.assertLessEqual(F(good,len(seen)),trials*F(n,5))

    def test_side_information_rank_drop(self):
        q=5
        for x in range(q):
            law_w=Counter(((u+x*v)%q,(u+v)%q) for u,v in product(range(q),repeat=2))
            self.assertEqual(max(law_w.values()),q if x==1 else 1)
            self.assertEqual(len(law_w),q if x==1 else q*q)

    def test_selected_interval(self):
        for total in range(1,25):
            for bad in range(total):
                for joint_bad in range(bad+1):
                    for joint_ok in range(total-bad+1):
                        lo,hi=law.selected_interval(F(joint_bad+joint_ok,total),F(bad,total))
                        self.assertTrue(lo<=F(joint_ok,total-bad)<=hi)

    def test_position_specific_bound(self):
        for b in [1,2,4,5,6]:
            h=law.selection_bounds(b)
            self.assertLessEqual(law.envelope_failure((b,)*372),F(h['failure_upper'])/65536)
        self.assertLess(F(law.selection_bounds(5)['failure_upper']),F(229,10000))

    def test_packed_dense_and_zero(self):
        self.assertEqual(law.fixed_source([(0,)*128]*5904),(0,0))
        self.assertEqual(law.fixed_source([(1,)*128]*5904),(372,0))


class DigitMoments(unittest.TestCase):
    def test_transform_histogram(self):
        examples=json.loads((distances.HERE/'distances.json').read_text())
        for ex in examples.values():
            basis=[pack(tuple(int(j==i) for j in range(128))) for i in range(128)]
            columns=[]
            for support in ex['supports']:
                c=tuple(int(i in support) for i in range(128))
                columns.extend(mul(x,c) for x in basis)
            a=[sum((x[j]&1)<<k for k,x in enumerate(columns)) for j in range(128)]
            h=[Counter(x.bit_count() for x in a),
               Counter((x^y).bit_count() for x,y in combinations(a,2)),
               Counter((x^y^z).bit_count() for x,y,z in combinations(a,3))]
            for k,r in enumerate(h):
                self.assertEqual(r,{int(d):n for d,n in ex['hist'][k].items()})
            pairs=[(i,j,a[i]^a[j]) for i,j in combinations(range(128),2)]
            hist=Counter()
            for i,j,p in pairs:
                for k in range(j+1,128):
                    x=p^a[k]
                    for l in range(k+1,128):
                        hist[(x^a[l]).bit_count()]+=1
            self.assertEqual(hist,{int(d):n for d,n in ex['hist'][3].items()})

    def test_fourier_digit_masses(self):
        for k in range(1,32):
            avg=sum((x*x-85.5)*cos(2*pi*x*k/32) for x in range(-16,16))/32
            self.assertAlmostEqual(avg,(-1)**k/(2*sin(pi*k/32)**2),places=9)
            a=abs(sum(complex(cos(pi*k*x/16),sin(pi*k*x/16)) for x in range(-8,8))/16)
            self.assertLess(a,0.638 if k%2 else 1e-12)

    def test_uniform_moments_via_binomial_expansion(self):
        raw=[F(1)]+[F(0)]*4
        for w in [1,2,2,2]*32:
            base=[sum((w*(i*i-tail.MEAN))**j for i in range(-16,16))/32 for j in range(5)]
            raw=[sum(comb(j,k)*raw[k]*base[j-k] for k in range(j+1)) for j in range(5)]
        self.assertEqual(raw,tail.moments([0]*4))

    def test_bad_support_is_real(self):
        data=json.loads((distances.HERE/'distances.json').read_text())
        self.assertEqual(data['initial']['minimum'][3],0)
        self.assertGreaterEqual(data['four']['minimum'][3],28)

    def test_tail_slack(self):
        r=tail.compute()
        self.assertGreaterEqual(r['low_only']['uniform_bits_after_nonce'],226)
        self.assertGreaterEqual(r['low_and_T']['uniform_bits_after_nonce'],206)
        self.assertLess(tail.tail(205,22000000,[tail.RHO**20]*4,True)['uniform_bits_after_nonce'],201)


if __name__=='__main__':
    unittest.main(verbosity=2)
