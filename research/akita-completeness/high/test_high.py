from collections import Counter
from decimal import Decimal as D,localcontext
from itertools import combinations,product
from math import comb,pi,sin,ceil
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json,unittest,sys
import prefix,walk,walsh
sys.modules.pop("bounds")
import rounding as r
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(ROOT/'reachability'))
import check as sparse
from law import row_law
def saved(name):
    return json.loads((HERE/(name+'.json')).read_text())

class Rounded(unittest.TestCase):
    def test_source(self):
        result=saved('graph')['results'][0]
        self.assertEqual(result['id'],'2026/1983')
        self.assertEqual(result['pdf_sha256'],sha256((ROOT/'refs/akita.pdf').read_bytes()).hexdigest())
        self.assertIn('#page=114',str(result))

    def test_hadamard_cost(self):
        def inp(k):return 1 if k%2 else 2*bool(k%16)
        def out(k):
            if not k%2:return 4*bool(k%32)
            return 1 if k%32 in [1,31] else 2
        for i,j in product(range(32),repeat=2):
            self.assertGreaterEqual(out(i+j)+out(i-j),inp(i)+inp(j))
            self.assertGreaterEqual(out(i),inp(i))

    def test_frequencies(self):
        a=lambda k:1/(2*sin(pi*k/32))
        self.assertLess(sum(map(a,range(1,32))),37)
        for v in [1,-1]:
            self.assertLess(sum(a(i)*a(j) for i,j in product(range(1,32,2),repeat=2)
                                if (i+v*j)%16==0),83)
        self.assertAlmostEqual(sum(a(i)*a(j) for i,j in product((8,24),repeat=2)),2)
        self.assertEqual([(i,j) for i,j in product(range(2,32,2),repeat=2)
            if (i-j)%16==(i+j)%16==0],[(8,8),(8,24),(16,16),(24,8),(24,24)])
        self.assertEqual(sum((2*i+1)**2*(-1 if i%2 else 1) for i in range(-16,16)),0)

    def test_degree_grouping(self):
        for d in [1,2]:
            for e,num1,num2 in product(range(d+1),range(15),range(9)):
                p=float(r.rho)**2
                y=sum(comb(num1,a)*comb(num2,b)*p**(num1-a+2*(num2-b))*(1-p)**a*(1-p*p)**b
                      for a in range(min(num1,d-e)+1) for b in range(min(num2,d-e-a)+1))
                self.assertLessEqual(y,float(r.projection(num1+2*num2+4*e,d))**2+1e-14)

    def test_moments_and_ceilings(self):
        b=saved('bounds')
        with localcontext() as ctx:
            ctx.prec=72
            self.assertEqual(r.D*62*D('21.25'),r.TRACE)
            self.assertEqual(4*31**2*D('21.25'),81685)
            counts=[r.cumulative(k) for k in range(1,17)]
            self.assertEqual(counts,sorted(counts))
            for name in ['new','old']:
                t=b[name]
                w=D(t['raw'])
                mean=(w.sqrt()+D(2*81685*152).sqrt())**2+D(62*114688)*D('21.25')
                self.assertEqual(ceil(mean),t['second_moment'])
                for row in t['bands']:
                    k=row['gap']
                    if k<10:
                        n=254*comb(128,k)*2**k*comb(30,k-1)
                        self.assertLess(n*2**row['bits'],2**129)
                    a,c=[D(row[i])/100 for i in ['A','C']]
                    x=D(218-row['bits'])*D(2).ln()
                    R=t['drift']+2*(x*(a*53816*w+c*row['K']*mean)).sqrt()
                    self.assertLessEqual(R,row['R'])
                    self.assertLessEqual((w+11000000+(w*114688).sqrt()+2*R)/1024,row['H'])
                    self.assertLessEqual(row['H'],t['high'])
            self.assertLessEqual(max(x['R'] for x in b['new']['bands']),48757000)
            self.assertEqual(int((D(850000*1024).sqrt()-D(11000000).sqrt())**2),b['triangle_raw'])
            for a,c,lo,hi in b['penalties']:
                x,y=D(lo)/100000,D(hi)/100000
                self.assertLess((y-D(a)*x*x/100).exp(),1+x+D(c)*x*x/100)

    def test_reverse(self):
        t=saved('bounds')['reverse']
        with localcontext() as ctx:
            ctx.prec=72
            cap=(D(850000*1024).sqrt()+D(11000000).sqrt())**2
            self.assertEqual(ceil(cap),t['raw_if_both_small'])
            mean=(cap.sqrt()+D(2*81685*152).sqrt())**2+D(62*114688)*D('21.25')
            for row in t['bands']:
                x=D(218-row['bits'])*D(2).ln()
                a,c=[D(row[i])/100 for i in ['A','C']]
                R=D(114688)/4+37*D(str(float(r.projection(31,1))))*(114688*mean).sqrt()
                R+=2*(x*(a*53816*cap+c*row['K']*mean)).sqrt()
                self.assertLess(R,row['R'])
                self.assertLessEqual(row['R'],t['max_negative_cross'])
            self.assertLess(850000*1024+(114688*cap).sqrt()+2*t['max_negative_cross'],t['necessary_raw'])
            self.assertLess(t['necessary_raw'],996000000)

    def test_union(self):
        with localcontext() as ctx:
            ctx.prec=72
            z=D(11)*D('1.001')*D(2)**-218
            r1=4096*D('1.009')*((z**11*2**24).ln()/12).exp()
            self.assertLess(r1+D(2)**-206+4096*D(-150).exp()+D(2)**-6906,D(2)**-182)
        rec,=[x for x in saved('../row4/bounds')['conditional']
              if x['high']==850000 and x['attempts']==4096]
        self.assertEqual((rec['groups'],rec['loss']),(1,0))
        self.assertLess(F(rec['total_millionths'],10**6)+F(1,4096),F(1,8))

class Controls(unittest.TestCase):
    def test_second_replay(self):
        data,d=sparse.replay(prefix.coins())
        fixture=saved('prefix')['flat']
        self.assertEqual(d['digest'],fixture['main_digest'])
        self.assertEqual([sum(v*v for y in data[l:h] for v in y) for l,h in
            [(0,1024),(1024,1108),(1108,1780)]],[fixture[k] for k in ['z','e','t']])
        self.assertEqual(d['counts'][:3],[[14,6,2,8],[8,2,4,6],[6,186,1600,12986]])

    def test_reference_packing(self):
        for i in range(512):
            f=walsh.physical(i//128,i)
            packed=sparse.tensor(dict(enumerate(walsh.logical(f))))
            self.assertEqual(tuple(packed.get(k,0) for k in range(128)),f)
        for i in range(1,512):
            self.assertEqual(sum((-1)**((i&j).bit_count()%2) for j in range(512)),0)

    def test_sign_counts(self):
        values=(0,1,4,1,0,3,2)
        masks=sorted(combinations(range(7),3),key=lambda s:s[::-1])
        for n in (1,4,12,15,len(masks)):
            expected=Counter(sum(values[k]*s for k,s in zip(m,signs)) for m in masks[:n]
                             for signs in product([1,-1],repeat=3))
            self.assertEqual(walsh.signed_law(values,3,n),[expected[k] for k in range(-12,13)])
        row=tuple(walsh.A[-k%128] for k in range(128))
        dist=row_law(row)
        self.assertEqual(walsh.signed_law(row),[dist[k] for k in range(-434,435)])

    def test_walk(self):
        d,n=5,9
        w=(1,2,2,2)*3
        coef=walk.weights(n,d,w)
        score=lambda s:walk.cost(s,True)
        h=walk.histogram(coef,d,1,1,score)
        brute=Counter()
        for seq in product([1,-1],repeat=d):
            z=0
            for mask in combinations(range(n),d):
                for i,u in enumerate(w):
                    x=sum(s if i>=j else -s for j,s in zip(mask,seq))
                    z+=u*score(x)
            brute[z]+=1
        self.assertEqual(brute,h)
        other=Counter({5:30,12:100,11:8})
        t=2*sum(h)//len(h)
        self.assertEqual(walk.excess(h,other,t,2),sum(p*q*max(0,2*(i+j)-t)
                         for i,p in h.items() for j,q in other.items()))

    def test_lower_bounds(self):
        for entry in saved('walk'):
            n=entry['support_prefix']
            self.assertLess(comb(n,31),2**98)
            ev,=entry['events']
            self.assertGreater(ev['sign_excess']*comb(n,31)**2*2**ev['lower_power'],
                               (entry['cap']-ev['threshold'])*2**258)

    def test_dictionary(self):
        x=saved('prefix')['dictionary']
        self.assertLessEqual(x['row_bits'],548)
        self.assertEqual(x['total']+x['margin'],24200000)
        self.assertGreater(x['margin'],0)
        self.assertLessEqual(saved("prefix")["flat"]["envelope"],495)

if __name__=='__main__':
    unittest.main(verbosity=2)
