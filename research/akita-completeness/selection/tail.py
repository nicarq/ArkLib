"""Directed rational bounds for the conditional L3 to L4 transition."""
from fractions import Fraction as F
from math import ceil, factorial, comb
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
Q = 2**32-99
MEAN = F(171,2)
M = 224*F(341,2)
N = 512
RHO = F(319,500)
DYAD = 2**72


def up(x):
    return F(ceil(x*DYAD),DYAD)


def exp_upper(x):
    assert 0<=x<=12
    term=total=F(1)
    for j in range(1,81):
        term *= x/j
        total += term
    return up(total + term*x/(81-x))


def geometry():
    schedules = json.loads((ROOT/'witness/input/fp32_dense.aks').read_text())['rows']
    s,=[r['schedule'] for r in schedules if r['schedule']['root']['input_witness_len']==2**30]
    l2,l3=s['recursive_folds'][1:3]
    for stage in [l2,l3]:
        group, = stage['params']['groups']['entries']
        assert group['opening']['opening_method']=='EvaluationTrace'
        assert group['profile']['inner']['matrix']['security_route']['Linf']['ring_dimension']==128
        assert group['opening']['fold_challenge_config']=={'count_pm1':31,'count_pm2':0}
        assert stage['params']['source_encoding']=={'TensorSubfieldProjection':{'extension_degree':4}}
        assert stage['params']['witness_chunk']['num_chunks']==1
    g2=l2['params']['groups']['entries'][0]
    g3=l3['params']['groups']['entries'][0]
    assert g2['opening']['num_digits_fold']==3 and g2['opening']['num_digits_open']==8
    assert g2['opening']['log_basis_open']==4 and g3['opening']['log_basis_open']==5
    assert g2['profile']['blocks']['live_blocks']==30
    assert g2['profile']['inner']['matrix']['output_rank']==10
    assert g2['profile']['inner']['matrix']['input_width']==1024
    assert g2['profile']['outer']['matrix']['sis_table_key']['ring_dimension']==128
    assert g3['profile']['blocks']['live_blocks']==12
    assert g3['profile']['inner']['matrix']['input_width']==512
    assert l2['output_witness_len']==l3['input_witness_len']==5904*128
    start = 3*1024 + 8*30
    assert start==3312 and start+8*30*10==5712
    assert (512*7-start)//8==34 and (512*11-start)//8==290
    assert 256*128 == 32768 and 32768*8 == 512*128*4
    assert 12*31*16 < Q//2
    assert 32**6*3 > Q//2 + 16*(32**6-1)//31
    assert (15*(32**7-1)//31) > Q//2
    x=F(3141,32000)
    assert 16*(x-x**3/6)*RHO > 1
    return dict(fresh_row_indices=[7,8,9,10], T2_interval=[3312,5712], T2_scalar_count=32768)


def moments(errors):
    def central(k):
        return sum((x*x-MEAN)**k for x in range(-16,16))/32
    assert central(1)==0
    m2=416*central(2)
    m3=800*central(3)
    m4=1568*(central(4)-3*central(2)**2)+3*m2*m2
    raw=[F(1),F(0),m2,m3,m4]
    return [up(x+M**j*errors[j-1]) if j else x for j,x in enumerate(raw)]


def hist_errors(hist):
    h=[sum(n*RHO**int(w) for w,n in r.items()) for r in hist]
    return [min(1,sum(F(factorial(j),factorial(j-d)*112**d)*h[d-1]
                      for d in range(1,j+1))) for j in range(1,5)]


def mgf(theta, errors):
    raw=moments(errors)
    assert all(v>=0 for v in raw)
    low=sum(raw[k]*theta**k/factorial(k) for k in range(4))
    x=theta*M
    remainder=exp_upper(x)-sum(x**k/factorial(k) for k in range(4))
    return up(low+remainder*raw[4]/M**4)


def uniform_T_factor(theta):
    def avg(j):
        return sum(exp_upper(theta*j*x*x) for x in range(-16,16))/32
    return up(F(2**32,Q)**4 * avg(1)**6 * avg(2)**18)


def tail(theta_million,u,errors,joint):
    theta=F(theta_million,10**6)
    group=mgf(theta,errors)
    base=224*MEAN*N+(86016 if joint else 0)
    rem=theta*(u-base)
    assert 0<rem<4096
    t=uniform_T_factor(theta) if joint else F(1)
    density=up(F(2**32,Q)**64)
    # Group 3072 T factors and 32768 earlier scalar comparisons into 512 copies.
    one=up(density*group*t**6)
    v=rem/N
    lower=sum(v**j/factorial(j) for j in range(33))
    one=up(one/lower)
    full=one**N*4096
    b=full.denominator.bit_length()-full.numerator.bit_length()
    if full*2**b>=1: b-=1
    assert full*2**b<1 and b>0
    return dict(theta_million=theta_million, threshold=u,
                single_position_mgf_upper_ppb=ceil(group*10**9), uniform_bits_after_nonce=b)


def no_support_condition():
    theta=F(42,10**6)
    u=17_000_000
    average=sum(exp_upper(theta*224*x*x) for x in range(-16,16))/32
    per_group=up((1+16*RHO**124)*average*F(2**32,Q)**64)
    x=theta*u/N
    lower=sum(x**j/factorial(j) for j in range(33))
    assert 4096*up(per_group/lower)**N < F(1,2**211)
    return dict(threshold=u, uniform_bits_after_nonce=211,
                ideal_bits_if_no_exposure_loss=transfer(211))


def transfer(bits):
    assert 7*bits-2>=8*175
    assert 6*F(1,2**175)+F(971,1000)**4096 < F(1,2**170)
    return (7*bits-2)//8


def compute():
    facts=geometry()
    cond=[RHO**28]*4
    examples=json.loads((ROOT/'selection/distances.json').read_text())
    assert all(min(examples[k]['minimum'])>=28 for k in ['four','paired','same'])
    assert min(examples['initial']['minimum'])==0
    assert all(all(x<=RHO**28 for x in hist_errors(examples[k]['hist']))
               for k in ['four','paired','same'])
    scalar=RHO**(31*4)
    assert 16*scalar < F(1,2**76)
    low=tail(215,10800000,cond,False)
    both=tail(205,22000000,cond,True)
    loose=tail(215,22200000,cond,True)
    for v in [low,both,loose]:
        v['ideal_bits_if_no_exposure_loss']=transfer(v['uniform_bits_after_nonce'])
        v['spare_density_bits']=v['uniform_bits_after_nonce']-201
    return dict(geometry=facts, squared_uniform_mean=85.5,
                centered_moment_ceilings=[ceil(v) for v in moments(cond)],
                uniform_low_mean=int(224*N*MEAN),scalar_relative_error_bits=76,
                any_challenge_tuple=no_support_condition(), low_only=low,low_and_T=both,looser_joint=loose,
                upper_residual=24200000-both['threshold'])


if __name__=='__main__':
    if not __debug__: raise RuntimeError("run with assertions enabled")
    print(json.dumps(compute(),indent=2))
