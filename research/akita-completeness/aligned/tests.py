from decimal import Decimal as R, localcontext
from fractions import Fraction as F
from hashlib import sha256
from collections import Counter
from pathlib import Path
import sys, gzip, json, unittest, copy
import energy
from energy import q
from run import keys, tensor, zero, coords, stream

base=Path(__file__).resolve().parent
def results():
    return [json.loads(s) for f in ('first','last') for s in (base/(f+'.jsonl')).read_text().splitlines()]
def source():
    return json.loads(gzip.decompress((base/'cases/score.json.gz').read_bytes()))

def exact_squares(n):
    d,e=Counter(),Counter()
    for i in range(-8,8):
        for j in range(-8,8):
            k=i*i+2*j*j
            d[k]+=1
            e[k]+=n*(32*i*i+192*j*j)
    terms=sorted((k,v,e[k]+k*v) for k,v in d.items() if k)
    coeffs=[1]
    for t in range(1,14336*n+1):
        y=sum((w-t*v)*coeffs[t-k] for k,v,w in terms if k<=t)
        z,r=divmod(y,t)
        assert z>=0 and r==0
        coeffs.append(z)
    assert sum(coeffs)==2**(512*n)
    return coeffs


class Checks(unittest.TestCase):
    def test_histogram(self):
        for n,v in tails.items():
            a=exact_squares(n)
            shift=512*n-96
            count=2**(512*n)
            for t,p in zip(v,a,strict=True):
                count-=p
                err=(t<<shift)-count
                self.assertGreaterEqual(err,0)
                self.assertLess(err,10**7<<shift)
    def test_schedule(self):
        catalog=(base.parent/'refs/schedule-catalog.tsv').read_text().splitlines()[93].split('\t')
        self.assertEqual(catalog[:2],['fp32_dense','final=30:1;precommitted='])
        self.assertEqual(catalog[3:6],['5242880','8388608','73231'])
        rows=(base.parent/'moving/controls/aligned.root').read_bytes()
        self.assertEqual(rows,''.join(f'{800+i%6} {i//6} 1\n' for i in range(56)).encode())
        self.assertEqual((base/'baseline.log').read_bytes(),(base.parent/'moving/controls/aligned.log').read_bytes())
        allkeys=keys()
        self.assertEqual([x['index'] for x in results()],list(range(5)))
        for rec,k in zip(results(),allkeys,strict=True):
            self.assertEqual(sha256(rows).hexdigest(),rec['root'])
            self.assertEqual(sha256(stream(k)).hexdigest(),rec['points'])
            _,_,t,a,r=coords(stream(k))
            self.assertEqual(tensor(t[2:],a,r),tuple(rec['tensor']))
            self.assertNotEqual(tuple(rec['tensor']),zero)
        rec=results()[0]
        for k in ('score.json','witness5','witness6'):
            self.assertEqual(sha256(gzip.decompress((base/'cases'/(k+'.gz')).read_bytes())).hexdigest(),rec[k])
    def test_rank(self):
        for i,rec in enumerate(results()):
            self.assertTrue(rec['tables'])
            self.assertEqual(rec['code'],0)
            lines=(base/f'cases/case{i}.log').read_text().splitlines()
            self.assertEqual(lines[-1],'remaining 0 pass 1')
            self.assertIn('joint 164',lines)
            self.assertEqual(lines.count('joint 2687 setup_words 131072'),2)
            total=0
            completed=[]
            for line in lines:
                if line.startswith('A2 '):
                    self.assertEqual(total,0)
                    completed.append(int(line.split()[1]))
                elif line.startswith('null '):
                    amount=int(line.split()[3])
                    self.assertTrue(1<=amount<=128)
                    total+=amount
                    self.assertEqual(total,int(line.split()[5]))
                elif line.startswith('joint 2687 '):
                    self.assertEqual(total,511)
                    total=0
            self.assertEqual((completed,total),([5,6],0))
            groups=[]
            both=0
            actual=[]
            for s in lines:
                if s.startswith('row '):
                    w=s.split()
                    actual.append((int(w[1]),int(w[7]),int(w[9])))
                if not s.startswith('group '):continue
                m=dict(zip(s.split()[::2],s.split()[1::2],strict=True))
                groups.append(int(m['group']))
                k=int(m['pair'])
                self.assertFalse(both&k)
                both|=k
                n,d=map(int,m['scalar'].split('/'))
                self.assertEqual(n,d)
                self.assertEqual(int(m['fixed'])+int(m['moving']),11+k.bit_count())
                self.assertGreaterEqual(int(m['margin']),4)
            self.assertEqual(actual,[(a,n,n) for a,n in enumerate([13,17,17,15]+[17]*6) for _ in range(2)])
            self.assertEqual(groups,[6,2,1,3,5,4,0,7])
            self.assertEqual(both,3)
    def test_positions(self):
        j=source()
        cols=j['columns']
        live={0,1,2,3,6,7,8,9,10,11,12,14,15,23,27,28,29}
        images={10*b+a for b in live for a in range(10)}-{90,120,140,280,123,143}
        self.assertEqual(len(images),164)
        for i,c in enumerate(cols):
            self.assertEqual(c[9],[0]*5)
            for b in range(12):
                self.assertEqual(c[b][0],int((512*b+i-3312)//8 in images))
        self.assertEqual(Counter(sum(x[0] for x in c) for c in cols),{0:16,1:80,2:152,3:128,4:136})
        self.assertEqual([j for j,c in enumerate(cols) if not any(x[0] for x in c)],[*range(176,184),*range(200,208)])
        self.assertEqual([sum(c[b][0] for c in cols) for b in range(6,12)],[272,344,384,0,232,80])
        a=results()[0]
        self.assertEqual(a,dict(a,**energy.analyze(j,tails)))
        for b,k in [(9,1),(7,0),(11,0)]:
            altered=copy.deepcopy(j)
            c=next(r for r in altered['columns'] if r[b][0] or b==9)
            c[b][k]^=1
            with self.assertRaises(AssertionError):energy.analyze(altered,tails)
    def test_envelope(self):
        self.assertLess(8*255*F(q,q-99*(170*128+256)),2**11)
        self.assertLess(energy.density,F(1001,1000))
        a=energy.budget(800000000,75000000000000,F(12,100),16)
        self.assertGreaterEqual(a['gap'],1620000)
        for k,u in zip(['joint_ppm','image_plane_ppm','retry_ppm','other_ppm'],[99,19,3,1],strict=True):
            self.assertLessEqual(a[k],u)
        for r in results():
            self.assertEqual((r['fresh'],r['holes']),(164,16))
            self.assertLessEqual(r['trace_upper'],800000000)
            self.assertLessEqual(r['variance'],75000000000000)
            self.assertLessEqual(r['reject_milli'],120)
            self.assertGreaterEqual(r['success_ppm'],999878)
            y=energy.budget(r['trace_upper'],r['variance'],F(r['reject_milli'],1000),16)
            self.assertEqual(r,dict(r,**y))
    def test_decimal(self):
        with localcontext() as ctx:
            ctx.prec=85
            t=R(8)/5
            a=R(2**32)/q
            d=R(q)/(q-99*21760)
            m=R(1036)/1024
            c=R(12)/(11*1024)
            theta=t/(38192*m)
            v=F(json.loads((base.parent/'single/bounds.json').read_text())['variance_upper'][0])
            v=R(v.numerator)/v.denominator
            single=1+t*R('0.638')**31+v*(t.exp()-1-t)
            f=single**496*(theta**2*88*416*a*R('35295.75')/(2*(1-684*theta))-430000*theta).exp()
            vp=11*416*a*R('35295.75')+R((11*224*1026)**2)*8/q**2
            mx=(496*19152+16*57344)*m+88*115248*a
            mp=11*115248*a+1
            self.assertLessEqual(mx,20680794)
            self.assertLessEqual(mp,1267730)
            self.assertLessEqual(vp,161513356)
            self.assertLess(f*R(1001)/880,R(19)/10**6)
            for row in results():
                price=d/(1-R(row['reject_milli'])/1000)
                gap=R(24900000-49152-430000)-c*row['trace_upper']-mx-mp
                self.assertEqual(row['gap'],int(gap))
                joint=(vp+c*c*price*row['variance'])/gap**2
                rest=d*(R(512)/2**42+R(-20).exp()+R(1)/2**512)+R(1)/2**501+d*1536**2*q**2/16**40
                total=rest+joint+price*f+R('-13.04').exp()
                self.assertEqual(row['success_ppm'],int((1-total)*10**6))

if __name__=='__main__':
    tails=energy.tail_table(Path(sys.argv.pop(1)))
    unittest.main()
