from decimal import Decimal as R, localcontext, ROUND_CEILING
from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
import csv
import json
import sys
import unittest

import prices
import envelope
import stage
from energy import q, rates, tail_table
from regenerate import records, all_records, score

base = Path(__file__).resolve().parent
saved = [json.loads(line) for line in (base / "prices.jsonl").read_text().splitlines()]
one = 2**96
unit = 10**9

def histogram(j, column):
    count = sum(row[0] for row in column)
    energy = sum(sum(row[1:]) for row in column)
    assert energy % 4 == 0
    fixed = energy//4 - 56*count + 224*int(80 <= j < 144 or 208 <= j < 240)
    return histogram_at(count,fixed)

def histogram_at(count,fixed):
    left = one
    for cut in range(26000, 60001, 500):
        if cut < fixed:
            continue
        right = tails[count][min(14336*count, cut-fixed)] if count else 0
        if right <= 2**54:
            right = 0
        weight = rates[cut]*unit
        assert weight.denominator == 1 and 0 <= right <= left
        yield int(weight), left-right
        if not right:
            return
        left = right
    raise AssertionError("could not clip")

class Checks(unittest.TestCase):
    def test_masses_and_log_mgf(self):
        with localcontext() as ctx:
            ctx.prec = 85
            exp = {(int(p*unit),t): (R(t)*p.numerator/p.denominator).exp()
                   for p in rates.values() for t in (3,40)}
            for i, (record, row) in enumerate(zip(all_records(), saved, strict=True)):
                first = second = peak = 0
                logs = {3:R(0), 40:R(0)}
                for j, col in enumerate(score(i,record)["columns"]):
                    masses = list(histogram(j,col))
                    self.assertEqual(sum(m for _,m in masses), one)
                    first += sum(y*m for y,m in masses)
                    second += sum(y*y*m for y,m in masses)
                    peak = max(peak,masses[-1][0])
                    for t in logs:
                        logs[t] += (sum(m*exp[y,t] for y,m in masses)/one).ln()
                self.assertEqual(F(first,unit*one), F(row["mean"]))
                self.assertEqual(F(second,unit**2*one), F(row["second"]))
                self.assertEqual(F(peak,unit), F(row["peak"]))
                for t,total in logs.items():
                    best = ((20+total)*1000/(512*t)).to_integral_value(rounding=ROUND_CEILING)
                    self.assertEqual(int(best), row[f"tilt{t}_milli"])
        self.assertEqual([r["tilt3_milli"] for r in saved], [29,29,29,30,29,29])
        self.assertEqual([r["tilt40_milli"] for r in saved], [18,18,18,19,18,18])

    def test_holdout(self):
        from hashlib import sha256
        limits = (base/"limits.json").read_bytes()
        holdout = json.loads((base/"holdout.json").read_text())
        self.assertEqual(sha256(b"akita aligned holdout v1\n" + limits).hexdigest(),holdout["seed"])
        self.assertEqual(holdout["root"], next(records())["root"])
        self.assertEqual(holdout["code"],0)
        self.assertTrue(holdout["tables"])
        src = score(5,holdout)
        self.assertFalse(envelope.fits(src,json.loads(limits)))
        self.assertFalse(holdout["fits"])
        missed = [sum(x > y for x,y in zip(row,cap,strict=True))
                  for row,cap in zip(envelope.groups(src),json.loads(limits),strict=True)]
        self.assertEqual(missed,holdout["violations"])
        self.assertEqual(sum(missed),96)
        self.assertGreater(holdout["variance"],75000000000000)
        self.assertEqual(saved[5]["distance"],1600372)

    def test_common_limits(self):
        limits = json.loads((base/"limits.json").read_text())
        self.assertEqual(envelope.reference(tails), limits)
        self.assertEqual([len(row) for row in limits], [16,80,152,128,136])
        for i,r in enumerate(records()):
            self.assertTrue(envelope.fits(score(i,r),limits))
        with localcontext() as ctx:
            ctx.prec = 85
            exp = {int(x*unit): (R(40)*x.numerator/x.denominator).exp() for x in rates.values()}
            total = R(0)
            for n,row in enumerate(limits):
                self.assertEqual(sorted(row),row)
                for fixed in row:
                    mass = list(histogram_at(n,fixed))
                    self.assertEqual(sum(m for _,m in mass),one)
                    total += (sum(exp[y]*m for y,m in mass)/one).ln()
            self.assertTrue(R("0.018") < (total+20)/(40*512) <= R("0.019"))
        limits[0][0] = 0
        self.assertFalse(envelope.fits(score(0,next(records())),limits))

    def test_joint_bound(self):
        with localcontext() as ctx:
            ctx.prec = 85
            a = R(2**32)/q
            density = R(q)/(q-99*170*128)
            price = density/R("0.981")
            c = R(12)/(11*1024)
            t = R("1.7")
            theta = t/(38192*R(1036)/1024)
            v = F(json.loads((base.parent/"single/bounds.json").read_text())["variance_upper"][0])
            single = 1 + t*R("0.638")**31 + R(v.numerator)/v.denominator*(t.exp()-1-t)
            plane = single**496*(theta**2*88*416*a*R("35295.75")/(2*(1-684*theta))-470000*theta).exp()
            vp = 11*416*a*R("35295.75") + R((11*224*1026)**2)*8/q**2
            mx = (496*19152+16*57344)*R(1036)/1024 + 88*115248*a
            mp = 11*115248*a+1
            rank = R(1)/2**501 + density*1536**2*q**2/16**40
            exhaustion = density/2**512
            retry = R("-13.04").exp()
            self.assertLess(plane, R("0.00000292"))
            self.assertLess(rank, R(1)/200000000)
            self.assertLess(exhaustion, R(1)/200000000)
            self.assertLess(retry, R("0.000003"))
            self.assertLessEqual(mx, 20680794)
            self.assertLessEqual(mp, 1267730)
            self.assertLessEqual(vp, 161513356)
            rest = density*(R(512)/2**42 + R(-20).exp()) + rank + exhaustion
            for record,row in zip(all_records(), saved, strict=True):
                gap = R(24900000-49152-470000) - c*record["trace_upper"] - mx - mp
                self.assertEqual(row["gap"], int(gap))
                distance = int(24900000-49152-470000-20680794-1267730-c*record["trace_upper"])
                self.assertEqual(row["distance"], distance)
                conservative = (161513356+c*c*R(1001)/981*record["variance"])/distance**2
                self.assertLessEqual(conservative, R("0.0001"))
                joint = (vp+c*c*price*record["variance"])/gap**2
                self.assertEqual(row["success_ppm"], int((1-rest-joint-price*plane-retry)*10**6))
                self.assertGreaterEqual(row["success_ppm"], 999893)

    def test_colex_threshold(self):
        self.assertLess(comb(126,31), 2**98)
        self.assertGreater(comb(127,31), 2**98)
        self.assertLess(F(31*comb(127,31),2**98), F(1807,50))

    def test_shared_nonce(self):
        outcomes = range(4)
        reject = [{0},{1}] + [set() for _ in range(510)]
        shared = F(sum(any(x in s for s in reject) for x in outcomes),4)
        bound = sum(F(len(s),4) for s in reject)
        self.assertEqual(shared, F(1,2))
        self.assertEqual(shared, bound)
        self.assertGreater(shared, 1-F(3,4)**2)
        reject[1] = reject[0]
        self.assertEqual(F(len(set.union(*reject)),4), F(1,4))
        self.assertLess(F(len(set.union(*reject)),4), bound)

    def test_first_hit_and_exhaustion(self):
        pmf = {None:F(19,1000), 0:F(1,1000), 1:F(980,1000)}
        for n in range(5):
            observed = dict.fromkeys(pmf,F(0))
            for tape in product(pmf,repeat=n):
                mass = F(1)
                for x in tape:
                    mass *= pmf[x]
                observed[next((x for x in tape if x is not None),None)] += mass
            self.assertEqual(sum(observed.values()),1)
            self.assertEqual(observed[None], pmf[None]**n)
            self.assertEqual(observed[1], pmf[1]*(1-pmf[None]**n)/(1-pmf[None]))

    def test_reject_bad_cap(self):
        with patch.dict(prices.rates,{26000:F(431,1000)}):
            with self.assertRaises(AssertionError):
                prices.staircase(0, [[0,0,0,0,0]], tails)

    def test_fail_closed_before_staging(self):
        with TemporaryDirectory() as temp:
            cache = Path(temp)
            with stage.pins.open() as f:
                entry = next(csv.DictReader(f, delimiter="\t"))
            src = cache / entry["repo"].replace("/", "_") / entry["path"]
            src.parent.mkdir(parents=True)
            src.write_bytes(b"\0")
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                stage.stage(cache/"out",cache)
            self.assertFalse((cache/"out").exists())

if __name__ == "__main__":
    tails = tail_table(Path(sys.argv.pop(1)))
    unittest.main()
