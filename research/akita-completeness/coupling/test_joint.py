import cmath
from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import comb,pi
from pathlib import Path
from random import Random
import json,unittest
import fold,moments,prefix_budget,spectrum_bound as s
HERE=Path(__file__).resolve().parent
def read(name):
    return json.loads((HERE/(name+'.json')).read_text())

class Joint(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.c=fold.coins()
        cls.rows,cls.group,_,_=fold.source(cls.c)
        cls.rec=read('fold')
        cls.bad=fold.rejects(cls.group)
    def test_graph(self):
        docs={p['id']:p for name in ['graph','rowgraph'] for p in read(name)['results']}
        for key,file,page in [('2026/1983','../refs/akita.pdf',171),('2026/156','hachi.pdf',23)]:
            d=docs[key]
            self.assertEqual(d['pdf_sha256'],sha256((HERE/file).read_bytes()).hexdigest())
            self.assertIn('#page='+str(page)+'"',json.dumps(d))
        for name in ['opus','opusrows']:
            self.assertEqual(list(read(name)['modelUsage']),['claude-opus-5-5'])
    def test_packing(self):
        self.assertEqual(prefix_budget.replay(self.c)[1]['digest'],self.rec['main'])
        self.assertEqual(len(self.c['setup']),1913)
        self.assertTrue(all(0<v<2**32-99 for v in self.c['setup'].values()))
        x,=[a for a,n in self.group.items() if n==70]
        self.assertEqual(x,tuple(-16 if i in range(16,47) else 0 if i>=96 and i!=111 else -8
                                 for i in range(128)))
        self.assertEqual(sum(j*j for j in x),64*190)
    def test_exact_boundaries(self):
        v=[y for y,n in self.group.items() if n==70][0]
        masks=set()
        for i in range(128):
            b=[(k,v[(i-k)%128]*(1 if i>=k else -1)) for k in range(128)]
            active=[(k,t//16) for k,t in b if abs(t)==16]
            self.assertEqual(len(active),31)
            if sum(comb(k,j+1) for j,(k,t) in enumerate(active))<2**98:
                masks.add(tuple(active))
        self.assertEqual(masks,set(self.bad))
        self.assertEqual(len(masks),96)
        self.assertEqual(F(len(masks),fold.SIZE),F(3,2**124))
        for c in masks:
            z=fold.energy(v,c)
            self.assertEqual(z.count(496),1)
            self.assertGreater(min(z),-496)
            self.assertTrue(all(-528<=-i<=495 for i in z))
            self.assertEqual(self.bad[c][0],sum((1+(i%4!=0))*j*j*4970 for i,j in enumerate(z))//64)
    def test_selection(self):
        a=self.rec
        total=fold.SIZE
        n=a['rejects']
        self.assertEqual(sum(h[-1] for h in a['rejected_scores']),n)
        self.assertEqual(min(w for w,_,_,_ in a['rejected_scores']),1397414900)
        self.assertEqual(F(a['one_raw_mean'])*total,F(a['selected_mean'])*(total-n)+F(a['rejected_mean'])*n)
        self.assertGreater(F(a['raw_decrease']),0)
        self.assertLess(F(a['raw_decrease']),F(2,10**28))
        self.assertLess(F(a['selected_variance']),F(a['one_variance']))
    def test_bounds(self):
        a=self.rec['first_success_lower']
        for x,y in zip(a,read('spectrum_bound')['events'],strict=True):
            self.assertEqual(x['raw'],y['raw'])
            self.assertLess(x['raw'],1397414900)
            self.assertEqual(x['rejected']+x['reverse_added'],96)
            lo=F(x['pass_count'],fold.SIZE)
            hi=F(y['union']-96*fold.SIZE,fold.SIZE*(fold.SIZE-96))
            self.assertTrue(F(1,2**x['lower_power'])<lo<hi<F(1,2**y['upper_power']))
    def test_spectral_envelope(self):
        rng=Random(7331)
        y=[-u//8 for u in next(x for x,n in self.group.items() if n==70)]
        axes=16
        cost=read('spectrum_bound')['spectral_ceilings']
        c,_=s.angular()
        for v,limit in zip(([1]*128,y),cost):
            d={j:abs(sum(x*cmath.exp(1j*j*i*pi/128) for i,x in enumerate(v))) for j in range(1,256,2)}
            rank=sorted(((7*d[j]+sum(d[(j+64*k)%256] for k in [1,2,3]))*d[j]/4 for j in range(1,128,2)),reverse=True)
            self.assertEqual([int(x)+1 for x in rank[:3]],limit)
            levels=s.costs(tuple(map(F,limit)),range(3969),axes)
            for _ in range(80):
                cs=[(k,rng.choice([1,-1])) for k in rng.sample(range(128),31)]
                m=max(abs(sum(e*(c+[-x for x in c])[(j-8*t)%256] for j,e in cs)) for t in range(axes))
                self.assertLessEqual(sum((1+(j%4!=0))*z*z for j,z in enumerate(fold.energy(v,cs))),levels[m])
    def test_pair_dp(self):
        rng=Random(14336)
        for _ in range(25):
            a=[rng.randrange(9) for i in range(12)]
            b,c=[sorted(rng.randrange(50) for i in a) for _ in range(2)]
            t=rng.randrange(500000)
            v=sum(x*y for i,x in enumerate(a) for j,y in enumerate(a) if 4906*b[i]+4970*c[j]>t)
            self.assertEqual(s.joint(a,b,c,t),v)
    def test_scalar_cells(self):
        rng=Random(314159)
        for _ in range(32):
            n=rng.randrange(2,9)
            a=[[rng.randrange(-3,4) for i in range(n)] for j in range(4)]
            w=[rng.randrange(1,5) for v in a]
            brute=defaultdict(lambda:[0,0,0])
            for x in product([-1,1],repeat=n):
                z=[sum(t*y for t,y in zip(v,x)) for v in a]
                score=sum(y*y*t for t,y in zip(w,z))
                for i in range(3):brute[z[0]][i]+=score**i
            self.assertEqual(moments.restricted(a,w,a[0]),dict(brute))
            for t in (25,60,220):
                l,u=moments.coupled(a,w,-8,6,t)
                r=moments.sign_pair(a,w,-8,6,t)
                self.assertTrue(l<=r['selected_upper']<=u)
    def test_pair_identity(self):
        a=read('moments')
        self.assertEqual(a[2]['interval'],[8,8])
        self.assertEqual(a[4]['interval'],[0,0])
        trace=read('../rawjoint/trace')['rich']['lower']
        value=next(r['all_supports_ppm'] for r in trace if r['above']==996000000)
        self.assertGreater(F(value*3,97*10**6)-F(2,2**182),F(18762,10**6))
        for v,w in product(range(-550,551,7),repeat=2):
            x,y=sorted([v,w])
            self.assertEqual(not(-528<=x and y<=495) and not(-528<=-y and -x<=495),
                             x<=-529 or y>=529 or x<=-496 and y>=496)
    def test_admission(self):
        cap=read('prefix_budget')
        self.assertEqual(cap['full'],13805888)
        self.assertLess(2549**2+2*2549*32*957+1024*915000,1100000000)
        self.assertLess(F(10**6-cap['pass_ppm'],10**6)**4096+F(3,2**124)**32,F(1,2**3494))
        self.assertTrue(all(-16<=y<16 for x in range(-528,496) for y in fold.r.split(x)))
if __name__=='__main__':unittest.main(verbosity=2)
