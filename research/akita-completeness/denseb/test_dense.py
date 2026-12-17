from pathlib import Path
import json
from fractions import Fraction as F
import re
import unittest
import next as stage
import bounds
import histogram as hist
from hashlib import sha256
from masks import challenges
from tape import tape

R=Path(__file__).resolve().parent

class DenseChecks(unittest.TestCase):
    def test_crt(self):
        p=stage.q
        self.assertEqual(pow(983270775,2,p),p-1)
        self.assertEqual(next(k for k in range(1,257) if pow(p,k,256)==1),64)
        self.assertLess(2*30**2,p)

    def test_root_ranges(self):
        blocks=(327,492,703,891,1010,359)
        I=set(range(172,2560,43))
        self.assertEqual(len(I),56)
        self.assertEqual(len(set(h//5 for h in I)),56)
        self.assertTrue(all(11*(b%128)>=640 for b in blocks))
        self.assertEqual(sorted({b//128 for b in blocks}),[2,3,5,6,7])
        self.assertTrue(all((16768+11*b)%256>=120 for b in blocks))
        self.assertEqual(4*512*128,128*2048)
        self.assertEqual(28032*2048+50688+2*(8*256+256)*16+11*256+8192+11*128,57546368)
        self.assertEqual(15808*128+110*2048*8+30720+40960+2048+8192+1024,3908608)

    def test_scalar_counts(self):
        costs=[]
        for file in [*(R/f'rank{k}.log' for k in range(3)),*(R/f'probe{k}.log' for k in range(8))]:
            text=file.read_text()
            rows=re.findall(r'formal (\d+)/(\d+) reserved (\d+) fresh ([ 0-9]+)',text)
            self.assertEqual(len(rows),3)
            for (got,required,kept,positions),target in zip(rows,[510,2044,3583 if file.name in ('rank0.log','rank1.log') else 4095],strict=True):
                self.assertEqual(int(required),target)
                self.assertEqual(int(got),target)
                self.assertGreater(int(kept)*128,target)
                costs.extend(512*n-4096*k for k,n in enumerate(sorted(map(int,positions.split())),1))
            self.assertEqual(text.count('minor '),10)
            self.assertEqual(text.count('common=228'),2)
        self.assertGreaterEqual(min(costs),512)

    def test_minor_addresses(self):
        for file in list(R.glob('rank*.log'))+list(R.glob('probe[0-7].log')):
            for line in file.read_text().splitlines():
                if not line.startswith('minor '):continue
                row=line.split()
                r=int(row[1])
                cells=[tuple(map(int,c.split('/'))) for c in row[6:]]
                n=6+(r in (1,7))
                self.assertEqual(len(cells),n)
                self.assertEqual(len({j for b,j,d in cells}),n)
                self.assertEqual(len({d//8 for b,j,d in cells}),n)
                for b,j,d in cells:
                    self.assertTrue(j<80 or j>=272)
                    self.assertTrue(0<=d<2400 and d//8%10>=5 and d//80 not in [1,4,12,13,14,23,24])
                    self.assertEqual(d,512*r+j-2400*(r==7) if b==12 else 512*b+j-3312)

    def test_scalar_union(self):
        q=stage.q
        self.assertLess((64+18)*F(q,q-99*16000),128)
        for k in range(1,7):
            self.assertLess(F(q**(k*128),16**((8*k+1)*128)),F(1,2**512))

    def test_bernstein_tail_grid(self):
        self.assertTrue(all(hist.cost(k)<hist.cost(k+500) for k in range(26000,53500,500)))
        for k in (0,7,10,25,100,180,199):
            x=F(k,10)
            self.assertGreaterEqual(hist.price(k)*hist.series(x),1)
        active=set(range(12))|set(range(15,23))|set(range(25,30))
        expected=[0]*512
        for b in active:
            for a in range(5,10):
                for k in range(8):
                    expected[(3312+80*b+8*a+k)%512]+=1
        actual=[sum(x[0] for x in r) for r in json.loads((R/'refined2.json').read_text())['columns']]
        self.assertEqual(actual,expected)
        self.assertEqual(max(actual),3)

    def test_later_budget(self):
        for k in range(3):
            b=stage.calculation(k)
            self.assertGreater(b['between_l3_l4_lower_ppm'],995000)
            self.assertEqual(b['correlated_pairs'],40 if not k else 0)
        self.assertLess(bounds.inclusion(),F(60453,10**6))
        self.assertLess(3250+1464+129+3+1,5000)

    def test_sample_chain(self):
        data=(R/'independent.bin').read_bytes()
        seeds=[int.from_bytes(data[i:i+32],'big') for i in range(0,len(data),32)]
        self.assertEqual(len(set(seeds)),8)
        self.assertNotIn(0,seeds)
        entries=[json.loads(line) for line in (R/'additional.jsonl').read_text().splitlines()]
        self.assertEqual(len(entries),8)
        for k,(seed,entry) in enumerate(zip(seeds,entries)):
            saved=(R/f'probe{k}.log').read_text().splitlines()[0]
            self.assertEqual(saved,f"{k} PASS {entry['tape']} {entry['coins']}")
            self.assertEqual(sha256(challenges(seed)).hexdigest(),entry['coins'])
            self.assertEqual(sha256(tape(seed)).hexdigest(),entry['tape'])
            self.assertGreater(entry['joint'],995000)
            self.assertGreaterEqual(entry['raw'],996750)
        self.assertLess(F(6876,10000)**8,F(1,20))
        self.assertGreater(F(6877,10000)**8,F(1,20))

if __name__=='__main__':unittest.main()
