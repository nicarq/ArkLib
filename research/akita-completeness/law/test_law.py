import itertools
import json
from fractions import Fraction as F
from math import comb
from pathlib import Path
import unittest
import bounds
import intervals
import next as stage
from verify import digits,mt,integer,terms,reduced

HERE=Path(__file__).resolve().parent

class LawChecks(unittest.TestCase):
    def test_field(self):
        q=stage.q
        self.assertTrue(all(q%i for i in range(2,65536)))
        self.assertEqual(983270775**2%q,q-1)
        self.assertEqual(next(i for i in range(1,129) if pow(q,i,256)==1),64)
        self.assertLess(2*30**2,q)

    def test_width(self):
        high=7*(2**32-1)//15
        for x in (-stage.q//2,0,1,high-1,high,high+1,stage.q//2,stage.q-1):
            p=list(digits(x,16,8))
            expected=x%stage.q
            if expected>high:expected-=stage.q
            self.assertEqual(sum(z*16**k for k,z in enumerate(p)),expected)
            self.assertTrue(all(-8<=z<8 for z in p))
        for x in range(-528,496):
            self.assertEqual(sum(v*32**k for k,v in enumerate(digits(x,32,2))),x)
        for x in (-529,496):
            with self.assertRaises(AssertionError):list(digits(x,32,2))

    def test_product(self):
        g=mt(7085)
        for n in (8,64,128,256):
            x,y=([next(g)%stage.q for _ in range(n)] for k in range(2))
            c=[0]*(2*n)
            for i,t in enumerate(x):
                for j,s in enumerate(y):c[i+j]+=s*t
            self.assertEqual(terms(integer(x)*integer(y),n),[z%stage.q for z in c])
            self.assertEqual([z%stage.q for z in reduced(integer(x)*integer(y),n)],
                             [(c[i]-c[n+i])%stage.q for i in range(n)])

    def test_permutation(self):
        blocks=[327,492,703,891,1010,359]
        active=[43*i for i in range(4,60)]
        last=[max(active[i::6]) for i in range(6)]
        self.assertEqual(len(set(k//5 for k in active)),56)
        self.assertTrue(min(last)>1408 and max(last)<2560)
        self.assertTrue(all(11*(b%128)>=640 for b in blocks))
        self.assertTrue(all(120<=(16768+11*b)%256<=245 for b in blocks))

    def test_conditional_minor(self):
        lines=(HERE/'rank.log').read_text().splitlines()
        self.assertEqual(len(lines),38)
        for i in (0,1):
            for k in (0,1):
                start=19*i+9*k+1
                self.assertIn(f'rank={24+i}/{24+i}',lines[start])
                count=0
                for r in range(8):
                    parts=lines[start+r+1].split()
                    self.assertEqual(int(parts[1]),r)
                    self.assertEqual(int(parts[3][3:]),int(parts[2][2:])+6)
                    cells=[tuple(map(int,s.split('/'))) for s in parts[5:]]
                    count+=len(cells)
                    self.assertEqual(len(cells),6+(r in (0,5)))
                    self.assertEqual(len(set(x[1] for x in cells)),len(cells))
                    self.assertEqual(len(set(x[2] for x in cells)),len(cells))
                    for b,j,t in cells:
                        self.assertTrue(t%10>=5 and (i==1 or t//10 not in (1,4)))
                        self.assertTrue(j<80 or j>=272)
                        self.assertEqual(t,((r*512+j-2400*(r==5)) if b==12 else (b*512+j-3312))//8)
                self.assertEqual(count,50)

    def test_pair_covariance(self):
        x=[F(2*i+1,2) for i in range(-8,8)]
        self.assertEqual(sum(x),0)
        self.assertEqual(sum(a*a for a in x)/16,F(85,4))
        self.assertLess(sum(a**4 for a in x)/16,3*F(85,4)**2)
        self.assertEqual(sum((i*i-F(43,2))**2 for i in range(-8,8))/16,F(1513,4))
        self.assertLess(bounds.inclusion(),F(60453,10**6))

    def test_cantelli(self):
        for values in itertools.product(range(-3,4),repeat=3):
            mean=F(sum(values),3)
            var=sum((x-mean)**2 for x in values)/3
            for t in range(1,4):
                self.assertLessEqual(F(sum(x-mean>=t for x in values),3),var/(var+t*t))

    def test_compressed_energy(self):
        for i in (0,1):
            j=json.loads((HERE/f'base{i}.json').read_text())
            s=bounds.score(j,i==0)
            self.assertGreater(s['estimates'][-1]['joint_success_lower_ppm'],995000)
            self.assertLess(s['max_reject_ppm'],237000)
            self.assertGreater(stage.calculation(i)['between_l3_l4_lower_ppm'],993000)

    def test_binomial_grid(self):
        D,N=intervals.D,intervals.N
        for k in (1,2,228,299,N):
            left=intervals.lower(k)
            self.assertLess(400*intervals.upper(k,left),D**N)
            self.assertGreaterEqual(400*intervals.upper(k,left+1),D**N)
        self.assertEqual(intervals.upper(2,145),D**N-(D-145)**N-comb(N,1)*145*(D-145)**(N-1))

    def test_numerical_grid(self):
        self.assertEqual(stage.V,F(141183,4))
        self.assertEqual(stage.calculation(0)['images_ppm'],4)
        self.assertEqual(stage.calculation(1)['images_ppm'],4)
        self.assertLess(stage.partial(),F(2140,10**6))
        self.assertLess(stage.low_plane(),F(6,10**6))
        self.assertEqual(1110000*10**6//989,stage.W)

if __name__=='__main__':unittest.main()
