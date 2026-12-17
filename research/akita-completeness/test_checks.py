"""Adversarial controls and exact finite comparisons."""
from itertools import product, combinations
from pathlib import Path
from math import gcd
from fractions import Fraction as F
import unittest
import json
from moments import unnormalized
from verify_moments import shifted
from certificate import check,check_dual,nonnegative
from tables import build,direct_check


def brute_force(d,a,b):
    def mul(x,y):
        out=[0]*d
        for i,s in enumerate(x):
            for j,t in enumerate(y):
                out[(i+j)%d]+=s*t*(1 if i+j<d else -1)
        return out
    moments=[0]*d
    for u in combinations(range(d),a):
        for w in combinations([i for i in range(d) if i not in u],b):
            for t in product([-1,1],repeat=a+b):
                c=[0]*d
                for i,j in enumerate(u+w):
                    c[j]=t[i]*(1 if i<a else 2)
                p=mul(c,[c[0]]+[-x for x in c[1:][::-1]])
                q=[1]+[0]*(d-1)
                for j in range(d):
                    moments[j]+=q[0]
                    q=mul(q,p)
    return moments


class Verification(unittest.TestCase):
    def test_small_exact_moments(self):
        count=0
        for d,a,b in [(4,1,1),(8,3,2),(8,3,0),(8,1,3)]:
            m=unnormalized(d,a,b,d-1)
            self.assertEqual(m,shifted(d,a,b,d-1))
            exact=brute_force(d,a,b)
            count+=exact[0]
            self.assertEqual([x*2**(a+b) for x in m],exact)
        self.assertEqual(count,22896)

    def test_distinct_sign_reversal(self):
        for d in (64,128):
            for i in range(d):
                for j in range(d):
                    if i==j:
                        continue
                    k=1+d//gcd(d,abs(i-j))
                    b=(1-k)*i
                    self.assertEqual(gcd(k,2*d),1)
                    self.assertEqual((k*i+b)%(2*d),i)
                    self.assertEqual((k*j+b)%(2*d),j+d)

    def test_each_strip_covers_right_edge(self):
        info=json.loads(Path("results/fourier.json").read_text())
        for d,slope,ranges in [(64,40,[(14,32),(6,15360)]),(128,80,[(3,10240)])]:
            columns=[i for a,b in ranges for i in range(a,b)]
            required=sum(-(-(x+1)//slope) for x in columns)
            self.assertEqual(info[str(d)]["cells"],required)
            if d==64:
                previous=sum(-(-x//slope) for x in columns)
                self.assertEqual(required-previous,383)

    def test_table_perturbation(self):
        tables,error=build(64)
        tables[0][1]+=3
        with self.assertRaises(AssertionError):
            direct_check(64,tables,error)

    def test_known_bad_dual(self):
        with self.assertRaises(ValueError):
            nonnegative([F(1,5),F(-1),F(1)],F(0),F(1))

    def test_production_fail_closed(self):
        for d in [64,128]:
            c=json.loads(next(Path("refs").glob(f"cert_d{d}_*.json")).read_text())
            m=json.loads(Path("results/moments.json").read_text())[str(d)]
            with self.assertRaisesRegex(ValueError,"Relative error budget exceeded"):
                check(d,m,F(1))
            c["moments_M0_to_M30"]["29"]="0"
            with self.assertRaisesRegex(ValueError,"Spectral moment mismatch at 29"):
                check_dual(d,m,c)

    def test_no_alias_guard(self):
        with self.assertRaises(AssertionError):
            unnormalized(64,31,11,64)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without Python optimization")
    unittest.main(verbosity=2)
