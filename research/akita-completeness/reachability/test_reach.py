import json
import unittest
from copy import deepcopy
from math import ceil
from fractions import Fraction as F
from pathlib import Path
from unittest.mock import patch

from check import replay, tensor
from forward import Q, make, solved_inverse, pack, challenge, check_challenge
from rare import counts, original, rare

HERE=Path(__file__).resolve().parent


class ReachTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.coins=json.loads((HERE/'coins.json').read_text())
        cls.plan=json.loads((HERE/'plan.json').read_text())

    def test_setup_word_read_elsewhere(self):
        c=deepcopy(self.coins)
        c['setup'][str(2048*645)]=1
        with self.assertRaises(AssertionError):
            replay(c)

    def test_challenge_sign_dependency(self):
        c=deepcopy(self.coins)
        c['signs'][0]['1']='negate'
        _,changed=replay(c)
        reference=json.loads((HERE/'forward.json').read_text())
        self.assertNotEqual(changed['digest'],reference['packed_sha256'])

    def test_zero_position_guard(self):
        c=deepcopy(self.coins)
        c['root'].append([2,0,1])
        with self.assertRaises(AssertionError):
            replay(c)

    def test_independent_unit_check(self):
        vectors=[]
        def record(v):
            inv=solved_inverse(v)
            vectors.append((v,inv))
            return inv
        with patch('forward.solved_inverse',record):
            make(self.plan)
        self.assertEqual(len(vectors),12)
        for v,w in vectors:
            for j in range(128):
                n=sum(v[i]*w[j-i]*(1 if i<=j else -1) for i in range(128))
                self.assertEqual(n%Q,int(j==0))

    def test_tensor_on_every_basis_vector(self):
        for i in range(128):
            xs=[0]*128
            xs[i]=1
            y=tensor({i:1})
            self.assertEqual(pack(xs),tuple(y.get(j,0) for j in range(128)))
            self.assertEqual(sum(v*v for v in y.values()),1 if i%4==0 else 2)

    def test_challenge_support(self):
        for h in range(4):
            check_challenge(challenge(h),h)
            with self.assertRaises(ValueError):
                check_challenge(challenge(h)[1:],h)

    def test_sparse_scope(self):
        counts(24)
        with self.assertRaises(AssertionError):
            counts(30)
        self.assertGreater(rare()['pass_lower_ppm'],29700)
        self.assertLess(original()['all_4096_success_upper_ppm'],5000)

    def test_exact_l4_threshold(self):
        r=json.loads((HERE/'check.json').read_text())['independent']
        self.assertLess(F(r['pass_upper']),F(19204,10**6))
        self.assertEqual(ceil(F(r['pass_upper'])*10**6),r['ppm'])


if __name__=='__main__':
    if not __debug__:
        raise ValueError('No Python optimization')
    unittest.main(verbosity=2)
