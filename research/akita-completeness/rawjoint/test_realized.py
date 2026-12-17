import unittest,json
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations,product
from collections import Counter
from realized import joint,moments
HERE=Path(__file__).resolve().parent
class Actual(unittest.TestCase):
    def test_integer_law(self):
        n=4
        v=[(2,0,-1,1),(1,1,-1,0),(0,2,-1,-2)]
        col=Counter([((0,v[0]),(1,v[1])),((0,v[2]),),((1,v[0]),),((1,v[0]),)])
        for limit in (3,5,6):
            states=sorted(combinations(range(n),2),key=lambda z:z[::-1])[:limit]
            self.assertEqual(joint(n,2,limit),[[sum(i in s and j in s for s in states)
                            for i in range(n)] for j in range(n)])
            cond=[]
            for sites in product(states,repeat=2):
                costs=[]
                for signs in product((-1,1),repeat=4):
                    acc=0
                    for parts,m in col.items():
                        for h in range(n):
                            y=sum(signs[2*r+i]*x[(h-k)%n]*(1 if k<=h else -1)
                                  for r,x in parts for i,k in enumerate(sites[r]))
                            acc+=m*(2-int(h%4==0))*y*y
                    costs.append(acc)
                cond.append((F(sum(costs),16),F(sum(x*x for x in costs),16)))
            avg=lambda f:sum(f(*u) for u in cond)/len(cond)
            mn=avg(lambda x,y:x)
            self.assertEqual(moments(col,n,2,limit),(mn,avg(lambda x,y:y-x*x),avg(lambda x,y:(x-mn)**2)))
    def test_reached(self):
        a=json.loads((HERE/'realized.json').read_text())
        b=json.loads((HERE/'../high/prefix.json').read_text())
        for name,v in a.items():
            self.assertEqual(v['source'],b[name]['sha256'])
            self.assertLessEqual(v['envelope'],495)
            _,x,y=map(F,v['exact_means'])
            self.assertTrue(v['joint_mean']-1<x+y<=v['joint_mean'])
            self.assertLess(y,b[name]['high_cap'])
if __name__=='__main__':unittest.main(verbosity=2)
