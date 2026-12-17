from collections import Counter
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from hashlib import sha256
import gzip
import re
import sys
import json
import unittest

root = Path(__file__).resolve().parent
previous = root.parent / "integrated"
sys.path.insert(0,str(previous))
from regenerate import all_records, score
from prices import raw, staircase, price_product, minimum_milli, tail_table, analyze

c = F(12,11*1024)
price = F(1001,981)
plane = F(292,10**8)*price
other = F(1,10**8) + F(1001,1000)*(F(512,2**42)+F(1,2**20))
rooms = [(800000000,75*10**12,1660000,91), (785000000,80*10**12,1676000,91),
         (800000000,80*10**12,1660000,93)]

def distance(trace):
    return int(24980000 - 49152 - 20680794 - 470000 - 1267730 - c*trace)

def loss(moment,d):
    return F(1,2**100) + (161513356+c**2*price*moment)/d**2

def records():
    prior = [json.loads(line) for line in (previous/"prices.jsonl").read_text().splitlines()]
    for i,(record,prices) in enumerate(zip(all_records(),prior,strict=True)):
        h,v = raw(score(i,record))
        d = distance(h)
        assert h == record["trace_upper"] and v == record["variance"]
        assert i == prices["index"] and prices["tilt40_milli"] <= 19
        assert d == prices["distance"]+80000 and d >= 1600000
        joint = loss(v,d)
        accepted = int((1-joint-plane-other)*10**6)
        bands = tuple(h<=mh and v<=mv for mh,mv,_,_ in rooms)
        assert any(bands[:2]) and bands[2] and accepted >= 999905
        yield (i,h,v,d,*(int(b) for b in bands),accepted)

def paired(tails):
    record=json.loads((root/"signed.json").read_text())
    baseline=next(all_records())
    assert record["code"]==0 and record["tables"] and record["fresh"]==164 and record["holes"]==16
    assert all(record[k]==baseline[k] for k in ("masks","points","fixture"))
    initial=(root.parent/"moving/controls/aligned.root").read_text()
    labels=[list(map(int,line.split())) for line in initial.splitlines()]
    paired="".join(f"{b} {k} {(-1)**(b+k)}\n" for b,k,s in labels)
    assert sha256(paired.encode()).hexdigest()==record["root"] != baseline["root"]
    assert sum((-1)**(b+k) for b,k,s in labels)==0 and len(labels)==56
    blob=gzip.decompress((root/"signed.json.gz").read_bytes())
    assert sha256(blob).hexdigest()==record["score_sha256"]
    src=json.loads(blob)
    assert all(record[k]==x for k,x in analyze(src,tails).items())
    limits=[staircase(j,col,tails) for j,col in enumerate(src["columns"])]
    h,v=raw(src)
    d=distance(h)
    tilt3,tilt40=[minimum_milli(price_product(limits,t),t) for t in (3,40)]
    assert tilt40<=19 and all(h<=mh and v<=mv for mh,mv,_,_ in rooms)
    ppm=int((1-loss(v,d)-plane-other)*10**6)
    print("trace","second_moment","distance","tilt3_milli","tilt40_milli","success_ppm",sep="\t")
    print(h,v,d,tilt3,tilt40,ppm,sep="\t")

def audit(names,report):
    expected = set(re.findall(r"#print axioms (\S+)",names.read_text()))
    seen = set()
    for line in report.read_text().splitlines():
        result = re.fullmatch(r"'(AkitaReach\.[\w.]+)' depends on axioms: \[(.+)\]",line)
        if not result or set(result[2].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
            raise ValueError(line)
        seen.add(result[1])
    if not expected or seen != expected:
        raise ValueError(seen ^ expected)
    print(f"All {len(seen)} additional theorems use only standard axioms.")

class Checks(unittest.TestCase):
    def test_rooms(self):
        self.assertLess(plane,F(3,10**6))
        self.assertLess(other,F(1,10**6))
        for h,v,d,ppm in rooms:
            self.assertLessEqual(d,distance(h))
            self.assertLessEqual(loss(v,d),F(ppm,10**6))
        self.assertGreater(loss(80*10**12,1660000),F(91,10**6))
        self.assertGreater(loss(80*10**12,1580000),F(100,10**6))

    def test_six(self):
        with localcontext() as ctx:
            ctx.prec=80
            rows=list(records())
            self.assertEqual(len(rows),6)
            self.assertEqual(rows[-1][4:7],(0,1,1))
            for _,h,v,d,_,_,_,ppm in rows:
                k=D(12)/(11*1024)
                gap=int(D(24980000-49152-20680794-470000-1267730)-k*h)
                self.assertEqual(gap,d)
                charge=(D(161513356)+k*k*1001*v/981)/gap**2 + D(1)/2**100
                charge+=D(292)/10**8*1001/981 + D(1)/10**8 + D("1.001")*(D(512)/2**42+D(1)/2**20)
                self.assertEqual(int((1-charge)*10**6),ppm)

    def test_square_transition(self):
        with localcontext() as ctx:
            ctx.prec=80
            for d in [1600000,1660000,1676000,2000000]:
                for x in [-d,0,1,d//2-1,d//2,d//2+1,d-1000,d-1,d,d+1]:
                    e = 24980000+x-d
                    p=min(D(1),D("31.02821")*e/776026197 + D("0.001126939")+D(1)/2**79)
                    self.assertLessEqual(p**4096,D(1)/2**100+(D(x)/d)**2)

    def test_shared_setup(self):
        fibers={}
        for a,b,k,l,m in product(range(5),repeat=5):
            prior = ((a+b)%5,k,(b+l)%5)
            fibers.setdefault(prior,Counter())[(a,m)]+=1
        self.assertEqual(len(fibers),125)
        for row in fibers.values():
            self.assertEqual(len(row),25)
            self.assertEqual(set(row.values()),{1})
        self.assertEqual(sum(v for (x,y),v in fibers[0,0,0].items() if x==y),5)
        selected=Counter({(x,y):v for (x,y),v in fibers[0,0,0].items() if x==y})
        self.assertEqual(len(selected),5)
        self.assertNotEqual(selected,fibers[0,0,0])

    def test_packed_digits(self):
        actual=list(product(range(7),repeat=2))
        full=list(product(range(8),repeat=2))
        def value(x):
            return F((x[0] ^ x[1])**2+3,9)
        expected=sum(map(value,actual))/len(actual)
        reference=sum(F(64,49)*value(x) for x in full if max(x)<7)/len(full)
        self.assertEqual(expected,reference)
        self.assertNotEqual(expected,sum(map(value,full))/len(full))
        self.assertLess(F(1,1-21760*F(99,2**32)),F(1001,1000))

    def test_changing_attempts(self):
        for r in [F(0),F(19,1000),F(3,4)]:
            actual=ideal=F(1)
            error=F(0)
            for i in reversed(range(17)):
                hit=F(i%7,7)
                reject=F((3*i+1)%11,11)
                actual=reject*actual+(1-reject)*hit
                ideal=r*ideal+(1-r)*hit
                error=max(error,abs(r-reject))
                self.assertLessEqual(abs(actual-ideal),error/(1-r))
        r=F(19,1000)
        self.assertEqual(1/(1-r),F(1000,981))
        self.assertGreater(1/(1-r),1)

    def test_weight_before_power(self):
        rare=F(1,1000)
        reached=F(2,5)
        q=F(19,1000)
        n=9
        correct=reached*(rare+(1-rare)*q**n)
        premature=reached*(rare+(1-rare)*q)**n
        self.assertGreater(correct,premature)
        self.assertEqual(correct,reached*rare+reached*(1-rare)*q**n)
        self.assertLess(correct,rare+q**n)

if __name__=="__main__":
    if sys.argv[1:2]==["--audit"]:
        audit(Path(sys.argv[2]),Path(sys.argv[3]))
    elif sys.argv[1:2]==["--signed"]:
        paired(tail_table(Path(sys.argv[2])))
    elif sys.argv[1:]==["--records"]:
        print("case","trace","second_moment","distance","original","lower_mean","wider",
              "success_ppm",sep="\t")
        for row in records():
            print(*row,sep="\t")
    else:
        unittest.main()
