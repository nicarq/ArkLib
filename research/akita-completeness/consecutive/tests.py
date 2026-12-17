import unittest,sys,json,gzip,re
from fractions import Fraction as F
from decimal import Decimal as R,localcontext
from hashlib import sha256
from run_cases import base as here,Path,stream,placement,coords,tensor,zero
from new import keys
from bounds_energy import q,budget
from witness import certificate

def read(name):
    return list(map(json.loads,(here/(name+'.jsonl')).read_text().splitlines()))
def scores():
    return read('results')+read('first')+read('last')
def logfile(i):
    return here/('cases' if i<8 else 'fresh')/f'case{i%8}.log'
def root_text(bucket,seed):
    return ''.join(f'{128*bucket+29+i%6} {k} {s}\n' for i,(_,k,s) in enumerate(placement(seed)))

class Checks(unittest.TestCase):
    def test_occurrences(self):
        pairs=[]
        for b in range(1019):
            read={11*(i%128)+d for i in range(b,b+6) for d in range(11)}
            for a in range(5,10):
                if set(range(64*a,64*a+64))<=read:pairs.append((b,a))
        self.assertEqual(pairs,[(29+128*t,5) for t in range(8)])
        self.assertEqual((here/'baseline.log').read_bytes(),(here.parent/'moving/controls/blocked.log').read_bytes())
        self.assertEqual(root_text(0,0),(here.parent/'moving/controls/blocked.root').read_text())
        self.assertIn('left 240 2',(here/'baseline.log').read_text())
    def test_sampling(self):
        original=(here/'input.sha256').read_text().splitlines()
        hashes={r.split()[1]:r.split()[0] for r in original}
        self.assertEqual(len(scores()),16)
        for i,(r,seed) in enumerate(zip(scores(),[0]*8+keys(),strict=True)):
            k=i%8
            self.assertEqual((r['bucket'],r['first']),(k,29+k*128))
            self.assertEqual(r['root'],sha256(root_text(k,seed).encode()).hexdigest())
            self.assertEqual(r['points'],sha256(stream(seed)).hexdigest())
            _,_,x,eta,rho=coords(stream(seed))
            self.assertEqual(tuple(r['tensor']),tensor(x[2:],eta,rho))
            self.assertNotEqual(tuple(r['tensor']),zero)
            for key in ['fixture','masks','points']:
                self.assertEqual(r[key]==hashes[key],i<8)
        self.assertEqual(len(set(x['fixture'] for x in scores())),9)
    def test_projections(self):
        reports=(here/'checked.log').read_text().splitlines()
        self.assertEqual(len(reports),24)
        for i,r in enumerate(scores()):
            lines=logfile(i).read_text().splitlines()
            n=len(lines[12].split())-1
            self.assertIn(f'cols 0 rank 0/{n}',lines[0])
            k=lines[13].split()
            self.assertEqual([int(k[j]) for j in (1,5,7,9)],[i%8,n,n,n])
            self.assertIn(f'joint {128*n+511} setup_words {128*int(k[3])}',lines)
            self.assertIn(f'recovered {r["fresh"]}',lines)
            self.assertEqual(int(lines[11].split()[1])+n,r['fresh'])
            nulls=[int(t.split()[3]) for t in lines if t.startswith('null ')]
            self.assertEqual(sum(nulls),511)
            if i<8:
                proof=gzip.decompress((here/f'certificates/case{i}.gz').read_bytes())
                self.assertEqual(sha256(proof).hexdigest(),r['certificate'])
                self.assertEqual(reports[i*3],f'Case {i} digest '+r['certificate'])
                self.assertEqual(reports[i*3+2],f'Joint dimension {128*n+511}')
                kinds=[name for name,_,_ in certificate(proof.decode())]
                self.assertEqual((kinds.count('right'),kinds.count('kernel'),kinds.count('corrected')),(n,4,1))
    def test_low(self):
        for i,r in enumerate(scores()):
            self.assertEqual(r['code'],0)
            self.assertTrue(r['tables'])
            lines=logfile(i).read_text().splitlines()
            self.assertEqual(lines[-1],'left 0 0')
            groups=set()
            pair=0
            for line in lines:
                if not line.startswith('group '):continue
                m=dict(zip(line.split()[::2],line.split()[1::2],strict=True))
                n,d=map(int,m['scalar'].split('/'))
                if n<d or int(m['margin'])<4:continue
                g=int(m['group'])
                b=int(m['pair'])
                self.assertNotIn(g,groups)
                self.assertFalse(pair&b)
                self.assertEqual(int(m['fixed'])+int(m['moving']),12+b.bit_count())
                self.assertLess(int(m['reserve']),int(m['width']))
                groups.add(g)
                pair|=b
            self.assertEqual((groups,pair),(set(range(8)),3))
    def test_bounds(self):
        a=budget(1150*10**6,190*10**12,F(52,100),0)
        for k,u in zip(['joint_ppm','image_plane_ppm','retry_ppm','other_ppm'],[913,46,3,1],strict=True):
            self.assertLessEqual(a[k],u)
        for r in scores():
            self.assertEqual(r['holes'],0)
            self.assertLessEqual(r['trace_upper'],1150*10**6)
            self.assertLessEqual(r['variance'],190*10**12)
            self.assertLessEqual(r['reject_milli'],520)
            self.assertGreaterEqual(r['success_ppm'],999037)
            y=budget(r['trace_upper'],r['variance'],F(r['reject_milli'],1000),0)
            self.assertEqual(r,dict(r,**y))
    def test_profile(self):
        row=(here.parent/'refs/schedule-catalog.tsv').read_text().splitlines()[93].split('\t')
        self.assertEqual(row[:2],['fp32_dense','final=30:1;precommitted='])
        self.assertEqual(row[3:6],['5242880','8388608','73231'])
    def test_regenerated(self):
        self.assertEqual(read('regenerated'),scores())
    def test_decimal_probabilities(self):
        with localcontext() as ctx:
            ctx.prec=85
            t=R(8)/5
            a=R(2**32)/q
            d=R(q)/(q-99*19200)
            e=R(8)/q**2
            m=R(1036)/1024
            c=R(12)/(11*1024)
            theta=t/(38192*m)
            v=F(json.loads((here.parent/'single/bounds.json').read_text())['variance_upper'][0])
            v=R(v.numerator)/v.denominator
            single=1+t*R('0.638')**31+v*(t.exp()-1-t)
            f=single**512*(theta**2*96*416*a*R('35295.75')/(2*(1-684*theta))-430000*theta).exp()
            vp=12*416*a*R('35295.75')+R((12*224*1026)**2)*e
            for row in scores():
                price=d/(1-R(row['reject_milli'])/1000)
                g=R(24900000-49152-430000)-c*row['trace_upper']-9805824*m-108*115248*a-1
                self.assertEqual(row['gap'],int(g))
                joint=(vp+c*c*price*row['variance'])/g**2
                rest=d*(R(512)/2**42+R(-20).exp()+R(1)/2**512)+R(1)/2**501+d*1536**2*q**2/16**40
                total=rest+joint+price*f+R('-13.04').exp()
                self.assertEqual(row['success_ppm'],int((1-total)*10**6))


if __name__=='__main__':unittest.main()
