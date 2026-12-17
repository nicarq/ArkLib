import json,unittest
from itertools import product,combinations
from collections import Counter
from decimal import Decimal as D,localcontext
from fractions import Fraction as F
from math import ceil,comb
from pathlib import Path
import geometry as g
import six as m
from test_four import val,moment,truncated
here=Path(__file__).resolve().parent
data=json.loads((here/'bounds.json').read_text())
src=json.loads((here/'geometry.json').read_text())

def rank(mat,p):
    v=[list(r) for r in mat]
    t=0
    for j in range(len(v[0])):
        k=next((k for k in range(t,len(v)) if v[k][j]%p),None)
        if k is None:continue
        v[k],v[t]=v[t],v[k]
        inv=pow(v[t][j],-1,p)
        for i in range(t+1,len(v)):
            a=v[i][j]*inv
            v[i]=[(x-a*y)%p for x,y in zip(v[i],v[t])]
        t+=1
    return t

def mul(x,y,n,p):
    v=[0]*n
    for a,b in product(x,y):
        d,j=divmod(a+b,n)
        v[j]=(v[j]+(-1)**d*x[a]*y[b])%p
    return tuple(v)
class Rows(unittest.TestCase):
    def test_low_recovery(self):
        n=8
        family=[{i:a,j:b} for i,j in combinations(range(n),2) for a,b in product([-1,1],repeat=2)]
        for c in ({0:1,2:1,3:-1},{1:-1,2:2,7:-2}):
            self.assertEqual(len({mul(c,v,n,16) for v in family}),len(family))
            self.assertLess(len({mul(c,v,n,2) for v in family}),len(family))
        self.assertEqual(mul({0:1,4:1},{0:8,4:8},n,16),(0,)*n)
    def test_balanced(self):
        for n in range(-62,63):
            a=(n+8)%16-8
            b=(n-a)//16
            self.assertTrue(-8<=b<8)
            self.assertEqual(a+16*b,n)
    def test_sources(self):
        got=Counter()
        for r in range(4,60):
            row,col=divmod(43*r*6,256)
            self.assertEqual((row,col),(r,2*r))
            for k in range(2048):
                b,j=divmod((3*col*2048+k)//128,1024)
                got[b,j//16,r]+=1
        self.assertEqual(set(got.values()),{2048})
        for v in src['sources']:
            self.assertEqual({(j,r) for b,j,r in got if b==v['block']},set(zip(v['low_slots'],v['rows'])))
    def test_rank_mod_span(self):
        p=5
        M=[[1,2,1],[1,2,1],[2,3,4],[3,1,0]]
        for target in [2,3]:
            self.assertEqual(rank(M,p),1+rank([v for j,v in enumerate(M) if j!=target],p))
        out=Counter(tuple(sum(x*y for x,y in zip(r,v))%p for r in M) for v in product(range(p),repeat=3))
        self.assertEqual(len([k for k in out if k[0]==0]),p**2)
    def test_hankel_count(self):
        for n,p in ((4,2),(3,3),(3,5)):
            c=Counter(rank([s[j:j+n] for j in range(n)],p) for s in product(range(p),repeat=2*n-1))
            for r in range(n):self.assertEqual(sum(c[i] for i in range(r+1)),p**(2*r))
    def test_affine_digits(self):
        p=7
        for d in [0,1,2,3]:
            for a in product(range(p),repeat=2):
                cnt=Counter()
                for x in product(range(p),repeat=2):
                    y=tuple(sum(a[j]*((x[j]>>k)&1) for j in range(2))%p for k in range(3) if d!=k)
                    cnt[y]+=1
                if any(a):self.assertLessEqual(max(cnt.values()),p*2**int(d<3))
    def test_shared_observations(self):
        p=3
        def joint(s,t):
            return tuple((a*x+b*y)%p for a,b in zip(s,t) for x,y in [(1,1)])
        B=[(1,2,0),(0,1,1)]
        A=[(1,0,1),(2,1,0)]
        for goal in product(range(p),repeat=2):
            counts=Counter()
            for u in product(range(p),repeat=3):
                for v in product(range(p),repeat=3):
                    if joint([sum(a*b for a,b in zip(f,u)) for f in A],
                             [sum(a*b for a,b in zip(f,v)) for f in B])==goal:counts[u]+=1
            self.assertEqual(len(counts),p**3)
            self.assertEqual(set(counts.values()),{p})
    def test_failed_example(self):
        t={b%128 for b in src['coverage']['example']}
        self.assertTrue(all(not g.passes(a,t) for a in g.PAIRS))
        self.assertEqual(src['coverage']['least_failing_residues'],6)
        self.assertTrue(all(g.passes(a,set()) for a in g.PAIRS))
    def test_stages(self):
        for a in (4,6,8):
            for b in (1,2,3,4):
                t=10*b+a
                y=divmod(3312+8*t,512)
                self.assertEqual(y[0],6 if b<3 else 7)
                self.assertEqual(y[1]%16,0)
                self.assertGreaterEqual(g.plane(t,0)[1],0)
    def test_geometric_count(self):
        total=306**56
        ways={(0,)*6:1}
        for _ in range(56):
            nxt=Counter()
            for v,n in ways.items():
                nxt[v]+=n*(102+sum(34 if x==2 else x for x in v))
                for i,x in enumerate(v):
                    if x<2:nxt[v[:i]+(x+1,)+v[i+1:]]+=n*(34-x)
            ways=nxt
        self.assertEqual(sum(ways.values()),total)
        good=sum(n for v,n in ways.items() if min(v[::2])==2 or min(v[1::2])==2)
        self.assertEqual(good,src['parity']['passing_choices'])
        self.assertGreater(good*10000,9993*total)
    def test_full_axis_split(self):
        for row in src['faces']:
            sets=[{16*j+k for j in faces for k in range(16)} for faces in row['faces'].values()]
            for bit,value in product(range(9),range(2)):
                sizes=[sum(((v>>bit)&1)==value for v in s) for s in sets]
                self.assertGreaterEqual(sum(c>=16 for c in sizes),2)
    def test_weights(self):
        for x,y,w in data['weights'].values():
            self.assertEqual(x*4+y+w,100)
            self.assertEqual(y%4,0)
            self.assertEqual(3*x+3*y//4+w,100-x-y//4)
    def test_ledger(self):
        self.assertEqual(data['remaining']+17480000+1300000+49152,24950000)
        self.assertEqual(data['mean_ceiling']-data['remaining'],102545)
        self.assertLess(data['selected']['millionths'],40000)
    def test_bands(self):
        with localcontext() as ctx:
            ctx.prec=64
            ln2=D(2).ln()
            den=D('1.001')
            for row in data['selected']['rows']:
                h=row['h']
                mode=row['mode']
                x,y,w={4:(18,8,20),3:(18,4,24),2:(20,8,12),1:(18,4,24)}[h]
                ns,nw={4:(4,0),3:(3,0),2:(2,0),1:(0,3)}[h]
                d=100-y//4
                a=d-x
                self.assertEqual(len(row['bands']),19)
                for b,i,k,_ in row['bands']:
                    t=D(i*a)/10**8
                    u=t*100/x
                    s=t*100/w
                    j=ceil(F(i*a,d))
                    response=256*(a*val(m.r.anchor(b,i)).ln()+d*val(m.r.anchor(b,j)).ln())
                    images=14*(moment(2,u)+D(2)**-1500*(459648*u).exp()).ln()
                    images+=4*truncated(u,True).ln()+4*truncated(u,False).ln()
                    p9=den*(D(513)/512)**32*moment(1,t*100/y)
                    ps=den*((D(9)/8)**16*moment(1,2*s).sqrt())**ns
                    ps*=((D(3)/2)**16*moment(1,8*s).sqrt().sqrt().sqrt())**nw
                    if mode==1:ph=(D(257)/256)**8*moment(1,4*s).sqrt().sqrt()
                    if mode==8:ph=(D(65)/64)**8*moment(1,16*s).sqrt().sqrt().sqrt().sqrt()
                    if mode>0:ps*=ph+D(2)**-500*(2*s*114912).exp()
                    z=(response+x*images+y*p9.ln()+w*ps.ln())/100
                    z+=7*den.ln()+moment(4,t).ln()
                    n=49+ns+nw+int(mode>0)
                    z-=t*(17480000-9805824-n*115248-(54-n)*344960)
                    self.assertEqual(max(0,int(-z/ln2)),k)
if __name__=='__main__':unittest.main()
