import cmath,json,unittest
from itertools import product
from math import pi,sqrt,sin,comb
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import spectrum as s
import layout_check as lm
HERE=Path(__file__).resolve().parent
def saved(name):
    return json.loads((HERE/(name+'.json')).read_text())

class RawTrace(unittest.TestCase):
    def test_source(self):
        record={r['id']:r for g in ('graph','tail-graph') for r in saved(g)['results']}
        for code,pdf in [('1983','../refs/akita.pdf'),('2146','2146.pdf'),('2898','2898.pdf')]:
            self.assertEqual(record['2026/'+code]['pdf_sha256'],sha256((HERE/pdf).read_bytes()).hexdigest())

    def test_rank_split(self):
        for n,d in [(128,31),(32,7)]:
            parts=list(s.cylinders(n,d,2**(comb(n,d).bit_length()-1)))
            self.assertEqual(sum(comb(k,w) for k,w,_ in parts),2**(comb(n,d).bit_length()-1))
            for k,w,top in parts:
                self.assertEqual(len(top)+w,d)
                self.assertTrue(all(i>=k for i in top))
    def test_character(self):
        for k in range(1,256):
            self.assertLessEqual(abs(sum(cmath.exp(2j*pi*k*x/128) for x in range(-8,8))/16),
                                 float(s.response(k))+1e-13)
            f=sum((((x+8)//16+8)%16-8)**2*cmath.exp(2j*pi*k*x/256) for x in range(256))/256
            upper=float(s.alpha(k)*s.lift(k)) if k%16 else 0
            self.assertAlmostEqual(abs(f),upper,places=9)
        for k in range(1,16):
            f=sum(x*x*cmath.exp(2j*pi*k*x/16) for x in range(-8,8))/16
            self.assertAlmostEqual(abs(f),float(s.alpha(k)),places=10)
    def test_folded_record(self):
        dat=saved('spectrum')
        def harmonic(k,d):
            a=abs(sum(cmath.exp(2j*pi*k*x/128) for x in range(16))/16)
            v=sqrt((1+a**4)/2)
            u=sqrt((1+a*a)/2)
            m=0
            for n,w,top in s.cylinders(128,31,2**98):
                m+=comb(n,w)*u**len(top)*((min(32,n)*u+max(n-32,0)*v)/max(1,n))**w/2**98
            return m**(d/2)
        for coeff in dat['stats']:
            d=coeff['blocks']
            raw=sum(harmonic(k,d)*abs(sin(pi*k/16)/sin(pi*k/256))/32/sin(pi*k/16)**2
                    for k in range(1,256) if k%16)
            self.assertTrue(0<=coeff['middle_ppm']-10**6*raw<1.001)
    def test_occupation(self):
        x=saved('layout')
        taps=set(x['assignment'].values())
        self.assertEqual(len(taps),6)
        self.assertTrue(all(b%128>=60 for b in taps))
        seen={int(k) for k in x['assignment'] if 43*int(k)>=640}
        self.assertTrue(taps.issubset({x['assignment'][str(r)] for r in seen}))
        pos={divmod(16768+11*b+s,256) for b in taps for s in range(11)}
        for k,j in enumerate(x['response']):
            self.assertTrue(j in lm.P if k<6 else any(col==j for _,col in pos))
            for a in range(10):
                slots={a*1024+48*j+u-k*1024 for u in range(48)}
                self.assertTrue(all(32<=x//16<640 and x//16 not in lm.I for x in slots))
        for v in (79,86,95,103):
            self.assertIn((15808+v*128)//1024,range(25,29))
    def test_packing_and_weights(self):
        for u in range(4):
            self.assertEqual(sum((2-(j%4==0))*(2-((j//4+u)%4==0)) for j in range(128)),392)
        for j in range(128):
            r=(j//4)%4
            self.assertEqual({(j//4+i*16)%4 for i in [-3,-2,-1,1,2,3]},{r})
        for i in range(4):
            self.assertEqual(sum((2-(k%4==0))**2 for k in range(128) if (k//4)%4==i),104)
    def test_group_variances(self):
        a=saved('trace')
        for name in ('core','rich'):
            b=a[name]
            radius=0
            for row in a['Z']:
                j,n,k=row['plane'],row['n'],row['seven']
                var=sum((421 if j==0 else 479) if u==v else
                        1.0001*(.501 if not j else 2.47 if max(u,v)<k else 3.47)**2
                        for u in range(n) for v in range(n))
                radius+=31*56*sqrt(52*var)
            radius+=sum(31*sqrt(52*1.0001*104*378.25*x['n']) for x in b['chunks'])
            self.assertTrue(0<=b['rms']-radius<=12+len(b['chunks']))
            for x in b['lower']:
                bound=1-F(b['rms'],b['reference']-x['above'])**2-F(472,100000)-2**23*F(s.Q,2**64)-F(1,2**110)
                self.assertEqual(int(10**6*bound),x['all_supports_ppm'])
                self.assertEqual(int(10**6*bound*3/97),x['first_raw_ppm'])
    def test_finite_moment_bound(self):
        for b in [(1,-2,3,0,2,7),(1,1,1,1,1,1),(-3,0,0,0,0,0)]:
            out=[]
            for row in product([-1,1],repeat=4):
                out.append(sum(x*row[i]*row[j] for x,(i,j) in zip(b,
                    [(i,j) for i in range(4) for j in range(i+1,4)])))
            self.assertEqual(sum(out),0)
            self.assertLessEqual(len(out)*sum(x**4 for x in out),15*sum(x*x for x in out)**2)
            self.assertGreaterEqual(97*sum(x>=0 for x in out),3*len(out))

if __name__=='__main__':unittest.main(verbosity=2)
