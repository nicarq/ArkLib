import json,sys,unittest,subprocess
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from decimal import Decimal as R,localcontext
from run import samples,instance,placement,tensor,coords,stream,zero,tables,old,analyze,tail_table
from bounds_energy import q,budget
here=Path(__file__).resolve().parent
def read(name):
    return list(map(json.loads,(here/name).read_text().splitlines()))
def scores():
    return read('results.jsonl')
def path(tag):
    folder='holdout' if tag.startswith('hold') else 'additional' if tag in ('fresh1','fresh3') else 'revised'
    return here/folder/tag

def keys():
    w=(here/'holdout.bin').read_bytes()
    return list(range(4))+samples()+[int.from_bytes(w[i:i+32],'big') for i in range(0,128,32)]
def rematerialize():
    tails=tail_table(Path('tails'))
    for key,rec in zip(keys(),scores(),strict=True):
        instance(key)
        for name in ('root','masks','points','fixture'):assert sha256(Path(name).read_bytes()).hexdigest()==rec[name]
        p=subprocess.run(['./moments','fixture','fixed'],capture_output=True,check=True)
        assert sha256(p.stdout).hexdigest()==rec['moments']
        tables(old.read(Path('.'),'fixed'))
        totals=analyze(json.loads(p.stdout),tails)
        assert rec==dict(rec,**totals)
        print(rec['tag'],totals['fresh'],totals['trace_upper'],totals['variance'],totals['reject_milli'],totals['success_ppm'],flush=True)

class PlacementTests(unittest.TestCase):
    def test_schedule(self):
        r=(here.parent/'refs/schedule-catalog.tsv').read_text().splitlines()[93].split('\t')
        self.assertEqual(r[:2],['fp32_dense','final=30:1;precommitted='])
        self.assertEqual(r[3:6],['5242880','8388608','73231'])
    def test_root(self):
        self.assertEqual(len(set(keys())),16)
        for seed,z in zip(keys(),scores(),strict=True):
            entries=placement(seed)
            printed=''.join(f'{b} {k} {s}\n' for b,k,s in entries)
            self.assertEqual(printed,path(z['tag']).with_suffix('.root').read_text())
            self.assertEqual(sha256(printed.encode()).hexdigest(),z['root'])
            self.assertEqual(len({(b,k) for b,k,s in entries}),56)
            self.assertEqual(len({b for b,k,s in entries}),6)
            self.assertEqual(len({k for b,k,s in entries}),z['positions'])
            self.assertEqual(len({(b,k//5) for b,k,s in entries}),z['coefficients'])
            self.assertTrue(all(0<=b<1024 and 0<=k<2560 and abs(s)==1 for b,k,s in entries))
            w=stream(seed)
            _,_,tail,eta,rho=coords(w)
            self.assertEqual(sha256(w).hexdigest(),z['points'])
            self.assertEqual(tensor(tail[2:],eta,rho),tuple(z['factor']))
            self.assertNotEqual(tuple(z['factor']),zero)
    def test_progression(self):
        a=read('fresh.jsonl')
        b=read('revised.jsonl')
        self.assertEqual([i for i,r in enumerate(a) if not r['rank']],[0,1,3,5])
        self.assertEqual([i for i,r in enumerate(b) if not r['rank']],[1,3])
        for i,(x,y,z) in enumerate(zip(a,b,scores()[4:12],strict=True)):
            for k in ('root','fixture','blocks','masks','points','factor'):
                self.assertEqual((x[k],y[k]),(z[k],z[k]))
            self.assertEqual(z,read(f'additional/fresh{i}.json')[0] if i in (1,3) else y)
            if x['rank']:self.assertEqual(x,z)
        self.assertEqual(scores()[12:],read('holdout.jsonl'))
        self.assertEqual(scores()[:4],read('pilot.jsonl'))
    def test_ranks(self):
        for z in scores():
            self.assertTrue(z['rank'])
            lines=path(z['tag']).with_suffix('.log').read_text().splitlines()
            self.assertEqual(lines[-1],'left 0 0')
            active=list(map(int,lines[12].split()[1:]))
            self.assertEqual(len(active)*5-len(lines[10].split()[1:]),z['fresh'])
            self.assertEqual(lines[11],'fresh '+str(z['fresh']))
            self.assertTrue({12,13,14,23}<=set(active))
            groups=set()
            B=0
            for line in lines:
                if not line.startswith('group '):continue
                a=line.split()
                m=dict(zip(a[::2],a[1::2],strict=True))
                num,den=map(int,m['scalar'].split('/'))
                if num!=den or int(m['margin'])<4:continue
                g=int(m['group'])
                self.assertNotIn(g,groups)
                groups.add(g)
                b=int(m['pair'])
                self.assertFalse(b&B)
                B|=b
                self.assertEqual(int(m['fixed'])+int(m['moving']),12+b.bit_count())
                self.assertLess(int(m['reserve']),int(m['width']))
            self.assertEqual((groups,B),(set(range(8)),3))
    def test_controls(self):
        self.assertEqual([x['structural_code'] for x in read('controls.jsonl')],[1,1])
        a=(here/'controls/aligned.log').read_text().splitlines()
        self.assertNotIn('13',a[12].split()[1:])
        self.assertEqual(a[11],'fresh 77')
        b=(here/'controls/blocked.log').read_text().splitlines()
        self.assertIn('cols 0 rank 0/25',b[0])
        self.assertEqual(b[11],'fresh 100')
    def test_budget(self):
        self.assertTrue(F(q,q-99*(19200+256))<F(1001,1000))
        self.assertLess(8*255*F(1001,1000),2048)
        k=budget(1205000000,205*10**12,F(65,100),0)
        for n,x in zip(('joint_ppm','image_plane_ppm','retry_ppm','other_ppm'),(1422,63,3,1)):
            self.assertLessEqual(k[n],x)
        for z in scores():
            self.assertEqual(z['holes'],0)
            self.assertLessEqual(z['trace_upper'],1205000000)
            self.assertLessEqual(z['variance'],205*10**12)
            self.assertLessEqual(z['reject_milli'],650)
            self.assertGreaterEqual(z['success_ppm'],998511)
            y=budget(z['trace_upper'],z['variance'],F(z['reject_milli'],1000),0)
            self.assertEqual(z,dict(z,**y))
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


if __name__=='__main__':
    if sys.argv[1:]==['--moments']:rematerialize()
    else:unittest.main()
