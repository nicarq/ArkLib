import itertools
import unittest
from collections import Counter
from fractions import Fraction as F
from math import comb
from pathlib import Path
import sys

import bounds
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'witness'))
from prefix import pack, mul


class ProjectionTests(unittest.TestCase):
    def test_short_pair_limit(self):
        q = bounds.Q
        i = bounds.unit_certificate()['sqrt_minus_one']
        self.assertEqual((i**2 + 1) % q, 0)
        self.assertEqual((i - i*1) % q, 0)
        self.assertGreater(i, 16)

    def test_packed_energies(self):
        for seed in range(31):
            v = [(7*j + j*j*seed + seed)%32-16 for j in range(128)]
            self.assertEqual(sum(t*t for t in pack(v)),
                             sum((1 if j%4==0 else 2)*x*x for j,x in enumerate(v)))
            self.assertLessEqual(max(map(abs,pack(v))),32)

    def test_sampling_without_replacement(self):
        for v in itertools.product([F(1,5), F(3,4), F(3,2)], repeat=5):
            mean = sum(v)/5
            actual = sum(a*b*c for a,b,c in itertools.combinations(v,3))/comb(5,3)
            self.assertLessEqual(actual,mean**3)

    def test_identical_rows(self):
        q = 5
        laws = Counter()
        for u,v in itertools.product(range(q),repeat=2):
            x = (3*u+2*v)%q
            laws[x,x] += 1
        self.assertEqual(laws, Counter({(x,x):q for x in range(q)}))
        self.assertEqual(sum(laws.values()),q*q)
        self.assertNotEqual(len(laws),q*q)

    def test_adaptive_leaf_projection(self):
        q = 5
        leaves = {}
        for a,b,c,d in itertools.product(range(q),repeat=4):
            x = (a+b)%q
            y = ((c if x else d)+x*b)%q
            t = (a+x*b+c+d)%q
            leaves.setdefault((x,y), Counter())[t] += 1
        self.assertEqual(len(leaves),q*q)
        self.assertTrue(all(v == Counter({i:q for i in range(q)}) for v in leaves.values()))

    def test_adaptivity_can_destroy_uniformity(self):
        q = 5
        observed = []
        for a,b in itertools.product(range(q),repeat=2):
            x,y = (b,-a) if a or b else (1,0)
            self.assertTrue(x or y)
            observed.append((a*x+b*y)%q)
        self.assertEqual(set(observed),{0})

    def test_all_5904_slots_monomial(self):
        c = (1,)*31+(0,)*97
        self.assertEqual(pack((1,)+(0,)*127),(1,)+(0,)*127)
        val = sum(sum(x*x for x in pack(tuple(rows*z for z in c)))
                  for rows in ([12]*272+[11]*240))
        self.assertLessEqual(val,bounds.dense()['upper_Z'])
        self.assertEqual(272*12+240*11,5904)

    def test_full_coefficient_occupancy_in_relaxation(self):
        a = (-1,0,0,0)*16+(-1,)*64
        self.assertEqual(pack(a),(-1,)*128)
        self.assertEqual(pack(tuple(2*j for j in a)),(-2,)*128)
        count = 0
        for j in range(512):
            sign = [1,-1]*4+[1,1,-1,-1]
            values = [-1]*10+([-1,-1] if j<272 else [-2,0])
            self.assertEqual(sum(x*y for x,y in zip(values,sign)),0)
            count += 128*sum(v!=0 for v in values)
        self.assertEqual(count,755712)

    def test_alternating_response(self):
        a = (1,)*128
        c = tuple((-1)**k for k in range(31))+(0,)*97
        self.assertEqual(set(mul(a,c)),{-1,1})

    def test_energy_threshold_is_material(self):
        self.assertGreater(bounds.admission(bounds.CAP)['pass_lower_ppm'],29000)
        with self.assertRaises(AssertionError):
            bounds.admission(24_300_000)

    def test_extreme_rank_charges(self):
        self.assertEqual(bounds.affine()['1']['max_residual_at_zero_defect'],10760000)
        self.assertLess(10760000-12*1024*3072,0)
        self.assertLess(12420000-11*1024*3072,0)


if __name__ == '__main__':
    unittest.main(verbosity=2)
