"""Rational certificates for one L4 joint event, not end-to-end completeness."""
from fractions import Fraction as F
from math import ceil, isqrt, comb
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
Q = 2**32 - 99
N = 128
S = 776026197
CAP = 24_200_000
B = 4096
EP = 12 * N * (6 * 16**2 + 4) * 7 // 4
SUFFIX = 2 * 24576
PER_Z = 2 * N * 16**2 * 7 // 4
RATIO = F(3102821, 100000)


def geometry():
    rows = json.loads((ROOT / "witness/input/fp32_dense.aks").read_text())['rows']
    r, = [v['schedule'] for v in rows if v['schedule']['root']['input_witness_len'] == 2**30]
    levels = [r['root']] + r['recursive_folds'][:4]
    for j, level in enumerate(levels):
        p, = level['params']['groups']['entries']
        matrix = p['profile']['inner']['matrix']
        route, = matrix['security_route']
        assert route == ('L2' if j == 4 else 'Linf')
        assert p['opening']['fold_challenge_config'] == dict(count_pm1=31, count_pm2=0 if j else 10)
        if j >= 2:
            assert p['opening']['opening_method'] == 'EvaluationTrace'
            key = matrix['security_route'][route]
            assert key.get('table_key', key)['ring_dimension'] == N
        if j == 2:
            assert p['opening']['log_basis_open'] == 4
        if j in (3,4):
            assert p['profile']['inner']['digits']['num_digits'] == 1
            assert p['profile']['blocks']['live_blocks'] == (12 if j == 3 else 8)
            assert matrix['input_width'] == (512 if j == 3 else 256)
            assert level['input_witness_len'] == N * (5904 if j == 3 else 1972)
            assert p['opening']['num_digits_fold'] == 2
            assert p['opening']['log_basis_open'] == (5 if j == 3 else 6)
        if j == 3:
            assert matrix['output_rank'] == 8 and p['opening']['num_digits_open'] == 7
        if j == 4:
            assert matrix['security_route'][route]['response_l2_sq_cap'] == S
    assert (512 * 2 + (12 + 12 * 8) * 7) * N + 24576 == 1972 * N
    assert 8 * 31 * 32 < Q//2
    assert 12 * 31 * 16 < Q//2
    assert Q//2 + 16 * (32**6 - 1)//31 < 3 * 32**6
    return [l['input_witness_len']//N for l in levels[3:5]]


def unit_certificate():
    assert all(Q % j for j in range(2, isqrt(Q)+1))
    order = next(h for h in range(1,257) if pow(Q,h,256) == 1)
    i = pow(2, (Q-1)//4, Q)
    assert order == 64 and i*i % Q == Q-1 and 2*16**2 < Q
    for a in range(-16,17):
        for b in range(-16,17):
            for sign in (-1,1):
                assert bool((a + sign*i*b) % Q) == bool(a or b)
    return dict(prime=Q, order_mod_256=order, sqrt_minus_one=i, pairs=33**2)


def upper_rate(step, rows, u):
    t = F(10000 + step, 10000)
    def avg(w):
        return sum(t**(w*x*x) for x in range(-16,16))/32
    groups = 256*rows
    lower = (u - rows*7168)//groups
    assert lower > 0
    rate = F(2**32,Q)**4 * avg(1)**6 * avg(2)**18 / t**lower
    upper = F(ceil(rate * 2**60), 2**60)
    assert 0 < rate <= upper < 1
    product = upper**groups
    bits = product.denominator.bit_length() - product.numerator.bit_length()
    if product*2**bits >= 1:
        bits -= 1
    assert product * 2**bits < 1
    return bits


def setup_transfer():
    eps = F(Q,2**64)
    assert Q*eps < 1 and 2*Q*eps**2 < F(1,2**31)
    assert 2**23*(2**8-1-8) < 2**31
    assert 7*201-2 >= 8*175
    assert 12*2**201 < 2**206
    return dict(max_independent_scalars=2**23, uniform_bits=201, ideal_iid_bits=175)


def sampler():
    stream = (ROOT/'refs/stream.rs').read_text()
    for terms in ['accept: (5999, 10_000)', 'fail_bits: (132, 100)',
                  'POOL_FAILURE_BITS: u128 = 161;', 'POOL_CHERNOFF_SCALE: u128 = 224;']:
        assert terms in stream
    shell = comb(N,31)*2**31
    assert shell.bit_length()==130
    p = F(12,25)*shell/2**130
    pool = next(b for b in range(8,600)
                if (b-7)*132 >= 100*(161+7*b.bit_length()) or
                (5999*b>80000 and (5999*b-80000)**2 >= 224*b*5999*10000))
    assert pool == 172
    fail = sum(comb(pool,j)*p**j*(1-p)**(pool-j) for j in range(8))
    assert fail < F(1,2**80)
    return dict(pool=pool, candidate_success_lower_ppm=int(p*10**6), failure_bits=80)


def admission(energy):
    cv = json.loads((ROOT / 'results/bounds.json').read_text())['128']['rational']
    assert F(cv['alpha']) >= F(12,25)
    assert 31*(1 + F(cv['excess'])) <= RATIO
    r = F(10213,10000)
    L = 7*57344 + 256
    a = ((r**32+r**-32)/2-1) / (32**2*8*N)
    power = (1 + a*L)**(8*31)
    enc = N*(r**-2016+r**-2081)*F(25,12)**8*(256 + F(energy,L)*(power-1))
    markov = RATIO*energy/S
    passed = (1-markov-enc)*(1-F(1,2**79))
    assert enc < F(26,10000) and passed > F(29,1000)
    assert (1-F(29,1000))**B + F(6,2**175) < F(1,2**170)
    return dict(energy_cap=energy, energy_failure_ppm=ceil(markov*10**6),
                encoding_failure_ppm=ceil(enc*10**6), pass_lower_ppm=int(passed*10**6),
                joint_exhaustion_bits=170)


def sparse():
    u, slope, limit = 1_203_000, 98_200, 26
    bits = upper_rate(37,1,u)
    assert bits >= 208
    assert F(10037,10000)**slope >= 2**523
    assert 512*16**128 == 2**521
    assert sum(F(1,4**j) for j in range(1,limit+1)) < F(1,3)
    total = lambda k: 12*u + k*slope + EP + SUFFIX + k*PER_Z
    assert total(limit) <= CAP < total(limit+1)
    return dict(max_nonzero_ring_entries=limit, per_row_base_bits=bits,
                upper_T=12*u+limit*slope, upper_source=total(limit),
                next_count_above_certificate=total(limit+1))


def dense():
    u = 1_290_000
    bits = upper_rate(28,1,u)
    assert bits >= 206 + 512
    assert 12 < 16
    z = 2*12*31*5904
    total = 12*u + EP + SUFFIX + z
    assert total <= CAP
    return dict(live_positions=5904, per_row_bits=bits, max_log2_dictionary=bits-206,
                upper_Z=z, upper_T=12*u, upper_source=total)


def affine():
    ans = {}
    for rows, step, u in [(1,15,1_120_000),(12,5,11_780_000)]:
        bits = upper_rate(step,rows,u)
        assert bits >= 206
        spare = CAP - (12//rows)*u
        ans[str(rows)] = dict(baseline_T=12//rows*u, per_group_bits=bits,
                              max_residual_at_zero_defect=spare,
                              Z_if_E_worst=spare-EP-SUFFIX,
                              max_residual_at_defect_128=spare-128*3072)
    return ans


def compute():
    return dict(live_positions=geometry(), short_unit=unit_certificate(), setup=setup_transfer(),
                sampler=sampler(), admission=admission(CAP), sparse=sparse(), dense_monomial=dense(), affine=affine())


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    print(json.dumps(compute(), indent=2))
