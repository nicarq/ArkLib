from itertools import product
from math import comb,ceil
from decimal import Decimal as D,getcontext
from fractions import Fraction as F
from pathlib import Path
import unittest,json
import pricing as p
import universal as u
import reprice
import faces
from random import Random

HERE=Path(__file__).resolve().parent

def load(name):return json.loads((HERE/(name+'.json')).read_text())

def trim(v):
    while v and not v[-1]:v.pop()
    return v

def gcd(a,b,q):
    a,b=trim(a[:]),trim(b[:])
    while b:
        while len(a)>=len(b):
            x=a[-1]*pow(b[-1],-1,q)
            for j,v in enumerate(reversed(b)):a[-1-j]=(a[-1-j]-x*v)%q
            trim(a)
        a,b=b,a
    return a

def convolution(a,b,q):
    out=[0]*(len(a)+len(b))
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]=(out[i+j]+x*y)%q
    return out

def neg(a,b,q):
    c=convolution(a,b,q)
    n=len(a)
    return [(v-w)%q for v,w in zip(c[:n],c[n:],strict=True)]

def rank(rows,q):
    rows=[a[:] for a in rows]
    piv={}
    for v in rows:
        for j,x in enumerate(v):
            if not x:continue
            if j not in piv:
                piv[j]=[z*pow(x,-1,q)%q for z in v]
                break
            v[:]=[(z-x*y)%q for z,y in zip(v,piv[j],strict=True)]
    return list(piv)

def map_test(a,c,q,stride):
    n=len(a)
    z=neg(a,c,q)
    g=gcd(c,z,q)
    assert len(gcd(c,[1]+[0]*(n-1)+[1],q))==1
    d=max(len(trim(c[:])),len(trim(z[:])))-len(g)
    v=next(i for i,x in enumerate(g) if x)
    def embed(a):return [x if not k else 0 for x in a for k in range(stride)]
    a,c,z=map(embed,(a,c,z))
    m=n*stride
    rows=[]
    for j in range(m):
        h=[int(k==j) for k in range(m)]
        left=convolution(z,h,q)
        right=convolution(c,neg(a,h,q),q)
        low,high=[(x-y)%q for x,y in zip(left,right,strict=True)][:m],[(x-y)%q for x,y in zip(left,right,strict=True)][m:]
        assert low==high
        rows.append(high)
    return sorted(rank(rows,q)),list(range(v*stride,(v+d)*stride))

class Test(unittest.TestCase):
    def test_profile_and_windows(self):
        self.assertEqual(faces.report(),load('faces'))

    def test_quotient_image(self):
        q=17
        rng=Random(1780)
        count=0
        for n in [3,4,6,8]:
            for _ in range(60):
                a=[rng.randrange(q) for _ in range(n)]
                c=[rng.choice([0,0,1,q-1]) for _ in range(n)]
                if len(gcd(c,[1]+[0]*(n-1)+[1],q))==1:
                    self.assertEqual(*map_test(a,c,q,2))
                    count+=1
        self.assertGreater(count,140)
        for a in product([0,1,2],repeat=4):
            for c in product([0,1,2],repeat=4):
                if len(gcd(list(c),[1,0,0,0,1],3))==1:
                    self.assertEqual(*map_test(list(a),list(c),3,1))

    def test_large_support(self):
        rng=Random(4096)
        for _ in range(24):
            a=[0]*128
            c=[0]*128
            for i,j in enumerate(rng.sample(range(64),41)):a[2*j]=(rng.choice([1,-1])*(1+(i>=31)))%faces.q
            for j in rng.sample(range(128),31):c[j]=rng.choice([1,faces.q-1])
            z=neg(a,c,faces.q)
            g=gcd(c,z,faces.q)
            v=next(i for i,x in enumerate(g) if x)
            self.assertGreaterEqual(max(len(trim(c[:])),len(trim(z[:])))-len(g),63)
            self.assertLessEqual(v,16)

    def test_nearly_repeated_mask(self):
        for aa in product([1,2,3,4],repeat=4):
            freq=[0]*11
            for signs in product([1,-1],repeat=4):
                freq[sum(a*b for a,b in zip(aa,signs))%11]+=1
            self.assertLessEqual(max(freq),comb(4,2))

    def test_every_tile(self):
        used=set()
        for r in (0,3,4,5):
            for k in range(64):
                tile=set(range(512*r+8*k,512*r+8*k+8))
                valid=[j for j in range(min(tile)//3,max(tile)//3+1) if {3*j,3*j+1,3*j+2}<=tile]
                self.assertEqual(len(valid),2)
                self.assertTrue(used.isdisjoint(valid))
                used.update(valid)
        self.assertEqual(len(used),512)

    def test_face_directions(self):
        for k in range(3):
            p1=load('faces')['p1'][k]
            for a in range(9):
                for l in range(2):
                    count=0
                    for pos in range(512):
                        j,z=divmod(512+pos,3)
                        if (pos>>a)&1!=l or z or pos>=510:continue
                        if j<224 or 128*k<=(j-224)*128%2048<128*(k+7):count+=1
                    self.assertEqual(count,p1[a][l])

    def test_fiber_with_omitted_values(self):
        weights=[1,2,2,2]
        coeffs=[[1,0],[1,1],[0,1],[2,2]]
        keep=[]
        for i in [1,2,3,0]:
            if len(rank([coeffs[j] for j in keep+[i]],5))>len(keep):keep.append(i)
        self.assertEqual(keep,[1,2])
        seen=set()
        for x,y in product(range(5),repeat=2):
            out=[(i+a*x+b*y)%5 for i,(a,b) in enumerate(coeffs)]
            excess=[w*(v*v-6) for w,v in zip(weights,out)]
            seen.add(tuple(out[i] for i in keep))
            omitted=sum(excess[i] for i in range(4) if i not in keep)
            self.assertLessEqual(sum(excess)-max(0,omitted),sum(excess[i] for i in keep))
        self.assertEqual(len(seen),25)

    def test_two_triple_mass(self):
        d=2**-24
        self.assertEqual(p.BAD22,F(64**2*6*2**48,6*faces.q**4))
        self.assertLess(p.BAD22,p.pow2(-67))
        self.assertEqual((4*d-2*d)*(4*d-d),6*d*d)
        self.assertLess(p.FACE_TESTS,p.pow2(-181))

    def test_class_mass(self):
        classes=list(p.classes())
        self.assertEqual(len(classes),47)
        self.assertEqual(sum(p.weight((n,a,e)) for n,a,e in classes if n in [6,10,11]),F(18,faces.q**4))
        self.assertLess(F(1009,1000)*p.pow2(-154)*p.pow2(-53),p.pow2(-206))
        self.assertLess(F(2**32,faces.q)**(44*2048),F(1003,1000))

    def test_packed_suffix(self):
        for a,b in product([-1,0,1],repeat=2):
            self.assertEqual((a+b)**2+(a-b)**2,2*(a*a+b*b))
        self.assertEqual(32*16**2+48*4*16**2,57344)
        self.assertLessEqual(32+48*4,256)
        self.assertEqual(256*7-1780,12)
        self.assertEqual(192-12,180)
        self.assertLess(8*31*32,faces.q//2)

    def test_encoding_and_old_bounds(self):
        getcontext().prec=66
        r=D('1.0213')
        for E,n in [(24950000,31155),(24980000,6111)]:
            a=((r**32+r**-32)/2-1)/2**20
            L=401664
            v=128*(r**-2016+r**-2081)/D('.48')**8*(256+D(E)/L*((1+a*L)**248-1))
            gap=D(776026197)-D('31.02821')*E
            v0=D(3875)/16256*20500000**2
            prob=(1-v0/(v0+gap**2)-D(ceil(10**8*v))/10**8)*(1-D(2)**-79)
            self.assertEqual(int(10**6*prob),n)
        L=7*57344
        a=((r**32+r**-32)/2-1)/(32**2*7*128)
        last=1+D('31.02821')*2*((r**62+r**-62)/2-1)/(62**2)
        v=(r**-2016+r**-2081)*128*last*(256+D(24980000)/L*((1+a*L)**217-1))/D('.48')**7
        self.assertEqual(ceil(v*10**9),1126939)
        self.assertEqual(u.encoding(24980000),1126939)
        self.assertEqual(u.constants(),load('universal')['constants'])

    def test_exhaustion_envelope(self):
        s=D('31.02821')/776026197
        for E in range(0,25200000,23117):
            f=min(D(1),s*E+D('0.001126939')+D(2)**-79) if E<=24980000 else D(1)
            self.assertLessEqual(f**4096,(D('0.000163')*(E-24980000)).exp())

    def test_result(self):
        ds=load('universal')
        self.assertEqual(ds['terms'],893)
        self.assertEqual([r['bits'] for r in ds['cases']],[178,174,172,171,170,169,168])
        self.assertEqual(ds['cases'][4]['d1100'],21)
        for r in ds['cases']:
            self.assertLessEqual(F(989*r['raw'],10**6),r['budget'])
            self.assertGreater(F(989*(r['raw']+1),10**6),r['budget'])

    def test_all_log_moments(self):
        for direct in (False,True):
            count,v=reprice.verify(direct)
            self.assertEqual(count,893)
            self.assertEqual(ceil(D(v)),34114 if direct else 98697)

if __name__=='__main__':unittest.main(verbosity=2)
