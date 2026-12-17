import itertools
import json
import unittest
from fractions import Fraction as F
from math import comb

from mass import point_bound, bits_bound, residue_rank
from history import (D, W, HERE, checks, levels, balanced, digits, offset_digits, negashift,
                     dot, correlations, gram, require, sample_source)
from prefix import pack,unpack,pattern,reverse_step,z_source,ZERO,pair,filter_test,mul,digest,golay
from residue import orbit,QUANT,SCALE,selected_digits


def direct_gram(blocks):
    result = []
    for i,xs in enumerate(blocks):
        for k,ys in enumerate(blocks[:i+1]):
            for s in range(D):
                total = 0
                for x,y in zip(xs,ys,strict=True):
                    total += sum(x[j]*y[j-s] for j in range(s,D))
                    total -= sum(x[j]*y[j-s+D] for j in range(s))
                if total:
                    result.append((i,k,s,total))
    return result


class Verification(unittest.TestCase):
    def test_carries_and_unique_encoding(self):
        for b,depth in [(4,3),(32,2),(64,2)]:
            lo = -b//2*((b**depth-1)//(b-1))
            for x in range(lo,lo+b**depth):
                self.assertEqual(digits(x,depth,b),offset_digits(x,depth,b))
            for x in [lo-1,lo+b**depth]:
                with self.assertRaises(ValueError):
                    digits(x,depth,b)
        self.assertEqual(digits(6,3,4),[-2,-2,1])
        self.assertNotEqual((balanced(6,16)-balanced(6,4))//4,digits(6,3,4)[1])

    def test_fast_gram(self):
        d=8
        v=[tuple(((a*j+7*j*j)%11)-5 for j in range(d)) for a in range(9)]
        for a,b in itertools.product((v[:3],v[3:6],v[6:]),repeat=2):
            slow=[sum(dot(x,negashift(y,k)) for x,y in zip(a,b)) for k in range(d)]
            self.assertEqual(correlations(a,b,d),slow)
            self.assertEqual(gram([a,b],d)[1],d*sum(x*x for x in slow))

    def test_small_signed_shell_variance(self):
        d,w = 4,2
        vs = [[(1,3,-2,4),(0,-2,1,3)],[(3,-1,0,2),(-2,1,1,-3)]]
        shell = [c for c in itertools.product((-1,0,1),repeat=d) if dot(c,c)==w]
        self.assertEqual(len(shell),2**w*comb(d,w))
        def output(row,c):
            return [sum(x*y for x,y in zip(c,col)) for col in zip(*(negashift(row,t) for t in range(d)))]
        energies = []
        for c1,c2 in itertools.product(shell,repeat=2):
            energies.append(sum((x+y)**2 for r1,r2 in zip(*vs)
                                for x,y in zip(output(r1,c1),output(r2,c2))))
        mean = F(sum(energies),len(energies))
        var = sum((e-mean)**2 for e in energies)/len(energies)
        off,cross = gram(vs,d)
        self.assertEqual(mean,w*sum(dot(v,v) for block in vs for v in block))
        self.assertEqual(var,2*F(w*(w-1),d*(d-1))*off + 4*F(w,d)**2*cross)

    def test_selection_size_bias(self):
        gates=[(0,0),(1,1),(1,0),(1,0)]
        for n in range(1,5):
            winners=[next((r for a,r in trial if a),None) for trial in itertools.product(gates,repeat=n)]
            accepted=[v for v in winners if v is not None]
            self.assertEqual(F(sum(accepted),len(accepted)),F(1,3))
            self.assertNotEqual(F(sum(accepted),len(accepted)),F(1,2))

    def test_filter_and_packing(self):
        x,y=pair()
        self.assertTrue(max(filter_test(x),filter_test(y))<(13*SCALE-351)**2)
        with self.assertRaises(ValueError):
            filter_test(ZERO)
        for r in pattern():
            self.assertEqual(unpack(pack(r)),r)
            self.assertEqual(dot(pack(r),pack(r)),7*dot(r,r)//4)
        for t in range(1,16):
            self.assertEqual(sum(sum(a[j]*a[j-t] for j in range(t,16)) for a in golay()),0)

    def test_obstruction_without_kronecker(self):
        a,b,_=levels()
        z=pattern()
        z3,s4=reverse_step(z,a)
        x,y=pair()
        for s,t,r in zip(s4[:256],s4[256:512],z,strict=True):
            self.assertEqual(tuple(u+v for u,v in zip(mul(s,x),mul(t,y))),r)
        s5=z_source(z,64,b.live)
        self.assertEqual(digest(s5),json.loads((HERE/'prefix.json').read_text())['l5_source_sha256'])
        active = [s5[i*128:(i+1)*128:2] for i in range(4)]
        self.assertTrue(all(v==ZERO for v in s5[1::2]+s5[512:]))
        self.assertEqual(direct_gram(active),[(i,i,0,12902400) for i in range(4)])
        self.assertEqual(4*31*12902400,1599897600)
        self.assertGreater(4*31*12902400,b.cap)
        active[0][0]=(0,)+active[0][0][1:]
        self.assertNotEqual(gram(active,D),(0,0))
        self.assertTrue(any(i!=j or t!=0 for i,j,t,x in direct_gram(active)))

    def test_periodic_obstruction(self):
        c,_=pair()
        self.assertTrue(all(balanced(x)==-32 for x in mul((-32,)*D,c)))
        self.assertEqual(orbit((32,)*D),[QUANT]*31)
        a=levels()[0]
        with self.assertRaises(ValueError):
            selected_digits(a,[F(0)]*a.positions,F(0))

    def test_guard_against_wrap(self):
        a=levels()[0]
        with self.assertRaisesRegex(ValueError,'wrap'):
            checks(a,[(10000000,)*D]*a.live,F(2))

    def test_point_mass_and_forced_parity(self):
        a,b,_ = levels()
        _,s4 = reverse_step(pattern(),a)
        info = point_bound(a,s4,F(1,2))
        self.assertEqual((info["rank_lower"],info["mod_two_rank"]),(1,0))
        self.assertFalse(info["constant_low_plane_excluded"])
        v = sample_source(b,33)
        self.assertEqual(residue_rank(b,v),7)
        c,_ = pair()
        for r in v[:24]:
            self.assertEqual(sum(mul(r,c))%2,sum(r)%2)
        with self.assertRaises(ValueError):
            bits_bound(1,0)

    def test_invariance_of_orbit_bounds(self):
        v=sample_source(levels()[1],33)[0]
        self.assertEqual(orbit(v),orbit(negashift(v,77)))
        self.assertEqual(orbit(v),orbit(v[::-1]))


if __name__=="__main__":
    require(__debug__,"no optimization")
    unittest.main(verbosity=2)
