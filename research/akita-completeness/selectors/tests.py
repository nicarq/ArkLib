from pathlib import Path
from fractions import Fraction as F
from decimal import Decimal as R, localcontext
from hashlib import sha256
from collections import Counter
import json,re,sys,unittest
import energy
from field import unit,zero,coords,add,mul,scale,eq,tensor
from point import stream,q
from draws import seeds
here=Path(__file__).resolve().parent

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

def trial_records():
    return [json.loads(s) for s in (here/'samples'/'trials.jsonl').read_text().splitlines()]
def scores():
    return [json.loads(s) for s in (here/'results.jsonl').read_text().splitlines()]

class Tests(unittest.TestCase):
    def test_slots(self):
        support=[327,492,703,891,1010,359]
        a0={43*r for r in range(4,60)}
        b0={11*(b%128)+d for b in support for d in range(11)}
        d0={(11*b+d)//8 for b in support for d in range(11)}
        self.assertEqual(d0&set(range(320,640)),{449,450,493,494})
        self.assertTrue(d0.isdisjoint(a0|b0|set(range(32))))
        self.assertTrue({34,35,193,194}.isdisjoint(a0|b0|d0|set(range(32))))
        self.assertEqual(len({i for i in range(64) if all(i+64*r not in d0|a0 for r in range(5,10))})*4,216)
        self.assertTrue(all(43*r*6==256*r+2*r for r in (17,40)))
        self.assertEqual({(15360+(327*11+d)//8)//256 for d in range(11)},{61})
        self.assertEqual({(15360+(1010*11+d)//8)//256 for d in range(11)},{65})
        self.assertEqual({(12288+32*r+i)//1024 for r in (17,40,65) for i in range(32)},{12,13,14})
        self.assertEqual({(15808+128*61+i)//1024 for i in range(128)},{23})
        self.assertTrue(all((16768+11*b+d)//256 not in range(68,77) for b in support for d in range(11)))
        self.assertTrue(all(pow(q,dim//2,2*dim)==1 and pow(q,dim//4,2*dim)!=1 for dim in (128,256,2048)))
        self.assertEqual(pow(983270775,2,q),q-1)

    def test_tensor(self):
        _,_,s,a,v=coords(stream(0))
        for n in range(7):
            z=zero
            for normal,endpoint in zip(eq(s[2:2+n]),eq(v[:n]),strict=True):
                c=zero
                for weight,elt in zip(eq(a),normal,strict=True):c=add(c,scale(weight,elt))
                z=add(z,mul(c,endpoint))
            self.assertEqual(z,tensor(s[2:2+n],a,v[:n]))
        self.assertEqual(tensor([zero],[zero,zero],[zero]),unit)
        self.assertEqual(tensor([zero],[unit,zero],[zero]),zero)
        self.assertEqual(tensor([zero],[zero,zero],[unit]),zero)

    def test_fresh_draws(self):
        z=trial_records()
        self.assertEqual(len(z),8)
        for i,(k,r) in enumerate(zip(seeds(),z,strict=True)):
            b=stream(k)
            p1,p2,p3,eta,rho=coords(b)
            self.assertTrue(all(x!=zero for x in p1+p2+p3+eta+rho))
            self.assertEqual(r['points'],sha256(b).hexdigest())
            self.assertEqual(i,r['index'])
            self.assertTrue(r['rankPass'])
            self.assertEqual(tensor(p3[2:],eta,rho),tuple(r['theta']))
            self.assertNotEqual(tuple(r['theta']),zero)
            self.assertEqual(r['moments'],sha256((here/'samples'/f'draw{i}.json').read_bytes()).hexdigest())

    def test_ranks(self):
        for f in [here/'rank.log',*sorted((here/'samples').glob('draw*.log'))]:
            a=f.read_text()
            self.assertEqual(list(map(int,a.splitlines()[0].split()[1:])),[b for b in range(30) if b!=24])
            self.assertTrue(all(v>0 for v in map(int,a.splitlines()[1].split())))
            self.assertEqual(a.count('common=216 rank=29/29'),2)
            ranks=re.findall(r'formal (\d+)/(\d+) reserved (\d+) fresh ([0-9 ]+)',a)
            for (x,y,z,m),(expected,u) in zip(ranks,[(510,39),(2555,52),(4095,63)],strict=True):
                self.assertEqual((int(x),int(y),int(z)),(expected,expected,u))
                for k,t in enumerate(sorted(map(int,m.split())),1):
                    self.assertGreaterEqual(512*t-4096*k,512)
            minor=[l.split() for l in a.splitlines() if l.startswith('minor ')]
            self.assertEqual(len(minor),10)
            for line in minor:
                r=int(line[1])
                triples=[tuple(map(int,v.split('/'))) for v in line[6:]]
                self.assertEqual(len({j for _,j,_ in triples}),6+int(r in (1,7)))
                self.assertEqual(len({d//8 for _,_,d in triples}),len(triples))
                for b,j,d in triples:
                    self.assertTrue(j<80 or j>=272)
                    self.assertEqual(d,512*b+j-3312 if b<12 else r*512+j-2400*(r==7))
                    self.assertTrue(0<=d<2400 and d//8%10>=5 and d//80!=24)
        self.assertLess(F(82*1001,1000),128)

    def test_digit_squares(self):
        tails=energy.tail_table(tailfile)
        for n,v in tails.items():
            a=exact_squares(n)
            shift=512*n-96
            count=2**(512*n)
            error=0
            for t,p in zip(v,a,strict=True):
                count-=p
                err=(t<<shift)-count
                if err<0:self.fail('Tail rounded down.')
                error=max(error,err)
            self.assertLess(error,10**7<<shift)
        with self.assertRaises(AssertionError):
            energy.tail_table(here/'draws.bin')

    def test_price_and_moment(self):
        with localcontext() as ctx:
            ctx.prec=85
            for x in [3*f for f in energy.rates.values()]+[F(20),F(8,5),F(1304,100)]:
                decimal=R(x.numerator)/R(x.denominator)
                exact=decimal.exp()*energy.D
                self.assertLessEqual(energy.expint(x,False),exact)
                self.assertGreaterEqual(energy.expint(x,True),exact)
        x=json.loads((here/'development.json').read_text())
        x['columns'][0][0][0]=1
        self.assertRaises(AssertionError,energy.rejection,x['columns'],energy.tail_table(tailfile))


    def test_schedule(self):
        import csv
        with (here.parent/'refs/schedule-catalog.tsv').open() as f:
            profile,=[r for r in csv.DictReader(f,delimiter='\t') if r['family']=='fp32_dense' and r['logical_key']=='final=30:1;precommitted=']
        self.assertEqual((int(profile['setup_fields']),int(profile['proof_bytes'])),(5242880,73231))
        self.assertIn("cutover=L2",profile['policy'])
        rows=json.loads((here.parent/'witness/input/fp32_dense.aks').read_text())['rows']
        s,=[r['schedule'] for r in rows if r['schedule']['root']['input_witness_len']==2**30]
        lv=[s['root'],*s['recursive_folds'][:3]]
        self.assertEqual([l['output_witness_len'] for l in lv],[57546368,3908608,755712,252416])
        self.assertEqual([(l['input_witness_len']-1).bit_length() for l in lv],[30,26,22,20])
        self.assertEqual([l['params']['open_matrix']['input_width'] for l in lv],[11264,1760,240,84])
        for a in lv:self.assertIn(f"out={a['output_witness_len']};",profile['policy'])

    def test_decimal_probabilities(self):
        with localcontext() as ctx:
            ctx.prec=85
            t=R(8)/5
            a=R(2**32)/q
            d=R(q)/(q-99*18560)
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
                rest=d*(R(512)/2**42+R(-20).exp()+R(1)/2**512)+R(1)/2**505+d*1536**2*q**2/16**40
                total=rest+joint+price*f+R('-13.04').exp()
                self.assertEqual(row['success_ppm'],int((1-total)*10**6))

    def test_constant_budget(self):
        k=energy.budget(1191000000,201000000000000,F(3,5))
        self.assertGreaterEqual(k['gap'],784500)
        self.assertLessEqual(k['image_plane_ppm'],55)
        self.assertLessEqual(k['joint_ppm'],1214)
        self.assertLessEqual(k['retry_ppm'],3)
        self.assertLessEqual(k['other_ppm'],1)
        self.assertGreaterEqual(k['success_ppm'],998727)
        self.assertLess(F(64,q**4)+F(1,q**2048),F(1,2**121))
        self.assertEqual(len(scores()),9)
        for r in scores():
            self.assertLessEqual(r['trace_upper'],1191000000)
            self.assertLessEqual(r['variance'],201000000000000)
            self.assertLessEqual(r['reject_milli'],600)
            self.assertGreaterEqual(r['success_ppm'],998727)

if __name__=='__main__':
    tailfile=Path(sys.argv.pop())
    unittest.main()
