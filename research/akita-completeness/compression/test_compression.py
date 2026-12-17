import unittest
from collections import Counter
from itertools import product
from fractions import Fraction as F
from geometry import Q, ROOT, WINDOWS, geometry, old_reads, after_A2
from reconstruct import binary, suffix, read_case, negacyclic, pack, mul
import conditions as bounds
import json


class Compression(unittest.TestCase):
    def test_slices_may_have_different_ranks(self):
        q=5
        points=list(product(range(q),repeat=2))
        outer=lambda x,y:(x+y)%q
        inner=lambda t,x,y: t*x%q
        actual=Counter()
        independent=Counter()
        for x,y in points:
            t=outer(x,y)
            actual[t,inner(t,x,y)]+=q
            for s in range(q):
                independent[s,inner(s,x,y)]+=1
                for z in range(q):
                    move=(y+z-t)%q
                    self.assertEqual(outer(x,move),z)
                    self.assertEqual(inner(s,x,y),inner(s,x,move))
        self.assertEqual(independent,actual)
        self.assertEqual(actual[0,0],q*q)
        self.assertEqual(actual[1,0],q)

    def test_outer_surjectivity_alone_fails(self):
        q=5
        actual=Counter((x,x*x%q) for x in range(q) for _ in range(q))
        replaced=Counter((y,y*x%q) for x,y in product(range(q),repeat=2))
        self.assertNotEqual(actual,replaced)

    def test_proper_CRT_pivot(self):
        q=5
        image={(a%q,0) for a in range(q)}
        self.assertEqual(len(image),q)
        self.assertEqual(len({(x,y) for x,y in product(range(q),repeat=2)}),q*q)
        i=pow(2,(Q-1)//4,Q)
        self.assertEqual(i*i%Q,Q-1)
        for t in (i,-i):
            self.assertEqual(len({(a+t*b)%Q for a,b in product(range(-8,8),repeat=2)}),256)

    def test_prior_kernel_can_be_coupled(self):
        coords=list(product(range(-2,2),repeat=4))
        q=17
        failures=[d for d in coords if (d[0]+3*d[1])%q==0 and (d[2]+3*d[3])%q==0]
        self.assertLessEqual(F(len(failures),len(coords)),F(1,4**2))

    def test_index_windows(self):
        self.assertEqual(len(geometry()),2)
        for i,r,a,b in WINDOWS:
            for j in range(a,b):
                p=512*r+j-2400*i-272
                self.assertTrue(0<=p<2048)
                self.assertFalse(a<=p%512<b)
                self.assertFalse(80<=j<272)
        self.assertEqual(len(after_A2()),244)

    def test_root_identifies_entire_A2(self):
        self.assertEqual(bounds.root_exposure()['remaining_A2_rank'],0)

    def test_three_free_bit_planes(self):
        u,rows,_,_,p=read_case(False)
        self.assertEqual([min(s) for s in p],[1984,3032])
        u[256]=4
        for b in (0,1,3,7):
            y=[(-((b+i)%8<<21))%Q for i in range(256)]
            y[0]=(y[0]-2)%Q
            out,mid,last=suffix(u,y)
            self.assertEqual(mid,(Q-4,)+(0,)*127)
            self.assertEqual(last,(Q-4,)+(0,)*63)
            self.assertTrue({j+80 for j,v in enumerate(out) if any(v)}
                            <= {82,122,123,124,125,126,127,210})
            self.assertFalse(any(any(p) for p in rows[5712:]))

    def test_family_mass(self):
        _,_,v,_,p=read_case(False)
        self.assertNotIn(2,v)
        self.assertEqual(len({min(row) for row in p}),2)
        self.assertTrue(all(min(row) not in after_A2()|set(range(64)) for row in p))
        self.assertEqual(bounds.family_mass()['ideal_upper_bits'],7167)

    def test_digit_layout(self):
        v=[0,1,Q-1,Q-2,2**31,7]
        bits=binary(v)
        self.assertEqual(bits[2],-1)
        self.assertEqual(bits[3],0)
        self.assertEqual(bits[len(v)+3],-1)
        self.assertEqual(set(bits),{0,-1})

    def test_independent_negacyclic(self):
        x=tuple((j*19)%Q for j in range(128))
        y=tuple(j%3-1 for j in range(128))
        self.assertEqual(negacyclic(x,y),tuple(z%Q for z in mul(x,y)))

    def test_sparse_threshold(self):
        r=bounds.sparse()
        self.assertLess(r['total_upper'],24200000)
        self.assertGreater(r['next_count'],24200000)

    def test_synthetic_intermediate(self):
        active=bounds.example()['S2_impulses']
        c=(1,)*31+(0,)*97
        z=[None]*3072
        for j in active:
            z[j*3]=pack(c)
        for dim,pivots,extra in bounds.example()['dimensions_and_pivots']:
            self.assertGreaterEqual(dim,12)
            for r,col in enumerate(pivots):
                self.assertEqual([k for k in range(6) if z[k*512+col]],[r])
            self.assertFalse(any(z[k*512+extra] for k in range(6)))

    def test_dense_two_images(self):
        r=json.loads((ROOT/'compression/trace.json').read_text())['original']['dense_both_F']
        self.assertTrue(r['rust_verified'])
        self.assertTrue(min(r['nonzero_F1'],r['nonzero_F2'])>0)
        self.assertGreater(r['admission']['upper_ppm'],25000)
        self.assertLess(r['admission']['refined_upper_ppm'],25000)


if __name__=='__main__':
    unittest.main(verbosity=2)
