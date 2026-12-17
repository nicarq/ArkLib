import unittest,json
from itertools import combinations,product
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from random import Random
from math import cos,pi,sin
import selected as s
HERE=Path(__file__).resolve().parent

class Selection(unittest.TestCase):
    def test_sum_and_product(self):
        for c,d in [([3,-3,2,1,1,0,2,-2,1],3),([1,1,-2,-3],2),([0,0],1)]:
            brute=Counter(abs(sum(c[i]*e for i,e in zip(sites,signs))) for sites in combinations(range(len(c)),d)
                          for signs in product([-1,1],repeat=d))
            law=s.count(c,d)
            self.assertEqual(law,[brute[i] for i in range(len(law))])
            prices=[3*i*i+1 for i in range(len(law))]
            for t in [9876,10000,177777,4906*prices[1 if len(law)>1 else 0]+4970]:
                self.assertEqual(s.pairs(law,prices,t),sum(x*y for i,x in brute.items()
                     for j,y in brute.items() if 4906*prices[i]+4970*prices[j]>t))
    def test_frequency_bounds(self):
        c,v=s.direction(s.A,s.W)
        a,b=s.angular()
        self.assertEqual(a,[round(128*cos(pi*i/128)) for i in range(128)])
        rng=Random(996000000)
        for case in range(140):
            pos=rng.sample(range(128),31) if case else range(31)
            co=[0]*128
            for i in pos:co[i]=rng.choice([-1,1]) if case%3 else 1
            vec=[2*sum(co[:i+1])-sum(co) for i in range(128)]
            e=sum(x*x*w for x,w in zip(vec,s.W))
            self.assertGreaterEqual(e*v,sum(x*y for x,y in zip(c,co))**2)
            self.assertLessEqual(abs(4*e-7*sum(x*x for x in vec)),4*1395)
            Z=sum(co[i]*complex(cos(pi*i/128),sin(pi*i/128)) for i in range(128))
            axis=max(range(16),key=lambda j:abs(Z.real*cos(pi*j/16)+Z.imag*sin(pi*j/16)))
            off=8*axis
            projection=abs(sum(co[i]*a[(i-off)%128]*(1 if i>=off else -1) for i in range(128)))
            self.assertLessEqual(e,b(projection))
    def test_bounds(self):
        read=lambda f:json.loads((HERE/(f+'.json')).read_text())
        result=read('selected')
        self.assertEqual(result['source'],read('realized')['flat']['source'])
        self.assertEqual(result['max_U'],3483648)
        for row in result['events']:
            self.assertLess(row['upper_count']<<row['upper_power'],1<<258)
            self.assertGreater(row['low_count']<<row['lower_power'],1<<258)
            self.assertLessEqual(row['low_count'],row['upper_count'])
            self.assertLess(row['high_above'],(row['above']**.5-result['max_U']**.5)**2/1024)
            self.assertLess(row['both_above'],result['min_U']+(row['above']**.5-result['min_U']**.5)**2/1024)
        event=next(v for v in result['events'] if v['above']==996000000)
        self.assertEqual([event[k] for k in ['lower_power','upper_power','high_above','both_above']],
                         [72,35,860952,2884606])
        self.assertLess(17*result['max_U']+17*64*event['high_above'],996000000)

if __name__=='__main__':unittest.main(verbosity=2)
