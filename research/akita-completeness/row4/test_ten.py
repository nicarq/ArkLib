from itertools import product,combinations
from collections import Counter
from pathlib import Path
from fractions import Fraction as F
from decimal import localcontext
import json,unittest
import address,windows,ten
from decimal_bound import check_numbers
from test_edges import intervals

here=Path(__file__).resolve().parent
layout=json.loads((here/'layout.json').read_text())
data=json.loads((here/'bounds.json').read_text())

class Ten(unittest.TestCase):
    def test_layout(self):
        s,=[r['schedule'] for r in json.loads((here.parent/'witness/input/fp32_dense.aks').read_text())['rows']
            if r['schedule']['root']['input_witness_len']==2**30]
        for l,d in [(s['root'],64),(s['recursive_folds'][0],128)]:
            g,=l['params']['groups']['entries']
            self.assertEqual(g['opening']['opening_method']['SubringCoefficientPacking']['challenge_subring_dimension'],d)
        self.assertEqual(g['opening']['num_digits_open'],8)
        self.assertEqual(g['profile']['blocks']['positions_per_block'],256)
        for r,t,u in product(range(16,60),range(4),range(128)):
            slot=8*((512*r+128*t+u)//256)//8
            self.assertEqual(slot,2*r+(t>=2))
        self.assertEqual([32*j//16 for j in range(64)],list(range(0,128,2)))

    def test_degenerate(self):
        for k,v,rs in layout['opening_faces']+[[-1,0,address.face(-1,0)]]:
            bit=lambda r:0 if k<0 or k>=8 else (2*r>>k)&1
            if not rs:
                self.assertTrue(all(bit(r)!=v for r in range(4,60)))
                continue
            self.assertTrue(all(r in range(16,60) and bit(r)==v for r in rs))
            self.assertEqual(len(set(rs)),4)
            self.assertTrue(all((r^rs[0]).bit_count()==1 for r in rs[1:]))

    def test_ratio_recovery(self):
        for p in (5,7):
            out=set()
            for a,b,c,d in product(range(2,p),repeat=4):
                base=(1-a)*(1-b)*(1-c)*(1-d)%p
                xs=(base,*(base*x*pow(1-x,-1,p)%p for x in (a,b,c)))
                self.assertNotIn(xs,out)
                out.add(xs)
            self.assertEqual(len(out),(p-2)**4)

    def test_clipped(self):
        bands={r:{(r*512+c)//3 for c in range(512)} for r in (0,3,4,5)}
        self.assertEqual(bands[4]&bands[3],{682})
        self.assertEqual(bands[4]&bands[5],{853})
        self.assertEqual(max(bands[0]),170)
        self.assertEqual(bands[4]&set(range(688,840)),set(range(688,840)))
        self.assertFalse(set.union(*bands.values())&set(range(192,432)))

    def test_high_sources(self):
        late=set(address.slots())|{109}
        blocks=set()
        for r in late:
            for i in range(128):
                j=(15808+128*r+i)%1024
                if any((3*j+t)//512 in (0,3,4,5) for t in range(3)):blocks.add(r)
        self.assertEqual(sorted(blocks),layout['needed'])
        inactive=sorted(r for r in late if (r in blocks or r>=82) and r not in range(86,97))
        self.assertEqual(inactive,layout['inactive'])
        self.assertEqual((len(blocks),len(inactive)),(21,17))

    def test_sources_for_five(self):
        for j in range(1024):
            b=18-int(j>=448)
            for a in range(b,b+5):
                r=(1024*a+j-15808)//128
                self.assertIn(r,range(16,60))
                self.assertNotIn(2*r,range(32))
                self.assertIn(82+2*r//8,range(86,97))

    def test_tiles(self):
        for r in (0,3,4,5):
            chosen=lambda a:(a+512*r)//3
            self.assertTrue(all(g for g in intervals(r,8)))
            for k,v in product(range(9),range(2)):
                groups=intervals(r,16 if k<3 else 8)
                ids=[min(chosen(i) for i in g if (i>>k)&1==v)
                     for g in groups if any((i>>k)&1==v for i in g)]
                self.assertEqual(len(set(ids)),32)
                self.assertFalse(set(ids)&{170,682,853})

    def test_windows(self):
        for n,w in [(5,2),(6,4),(7,5)]:
            out=Counter()
            for support in combinations(range(2*n),w):
                c=Counter(a%n for a in support)
                good=set()
                for a in range(n):
                    digits=[c[(a+i)%n] for i in range(4)]
                    if sum(digits)==1:good.add(digits.index(1))
                for l in range(1,4):
                    for axes in combinations(sorted(set(range(4))-good),l):out[axes]+=1
            for l in range(1,4):
                for axes in combinations(range(4),l):
                    self.assertEqual(out[axes],windows.count(axes,n,w))

    def test_affine_translation(self):
        for p in (5,7):
            for a,b in product(range(p),repeat=2):
                actual=[(x,y,z) for x,y,z in product(range(3),repeat=3)
                        if (z+x*x+y**3-a*x-b*y)%p==0]
                self.assertLessEqual(len(actual),3**2)
        for ks in layout['paths']:
            missing=set(i+d for i in ks for d in range(3))
            self.assertEqual(len(missing),12)
            for k in ks:
                self.assertNotIn(k^8,missing)
                missing-=set(range(k,k+3))

    def test_projection(self):
        p=ten.q
        i=983270775
        for u in (i,-i):
            self.assertEqual(len({(a+u*b)%p for a,b in product(range(-8,8),repeat=2)}),256)
            for a,b,c,d in product(range(-2,3),repeat=4):
                s=a+d+u*(b-c)
                t=c+b+u*(d-a)
                self.assertEqual((s+u*t-2*(a+u*b))%p,0)

    def test_weights(self):
        wt=[1 if j%4==0 else 2 for j in range(128)]
        lanes=[[wt[k+16*d] for d in range(8)] for k in range(16)]
        self.assertEqual(Counter(map(sum,lanes)),{8:4,16:12})
        self.assertEqual(sum(map(sum,lanes)),224)
        self.assertEqual([sum(map(sum,lanes[x:x+8])) for x in (0,8)],[112,112])

    def test_score(self):
        for n in (2,3,4):
            for d,c in product([F(k,8) for k in range(9)],range(1,10)):
                self.assertLessEqual((1+c*d)**n,1+n*c*d+((1+c)**n-1-n*c)*d*d)
            for weights in product(range(1,5),repeat=3):
                p=[F(x,sum(weights)) for x in weights]
                f=(1,2,7)
                self.assertLessEqual(sum(x*y for x,y in zip(p,f))**n,
                                     sum(x*x for x in p)*sum(y**n for y in f))

    def test_price(self):
        self.assertEqual(data['mean'],2074464)
        self.assertEqual(data['remaining'],1660848)
        self.assertEqual(len(data['selected']['rows']),10)
        self.assertGreaterEqual(data['selected']['bits'],175)

    def test_decimal(self):
        with localcontext() as ctx:
            ctx.prec=64
            for name in ('selected','histogram','nine','eight'):
                checks=list(check_numbers(data[name]))
                self.assertEqual(len(checks),190)
                for a,b in checks:self.assertEqual(a,b)
if __name__=='__main__':unittest.main()
