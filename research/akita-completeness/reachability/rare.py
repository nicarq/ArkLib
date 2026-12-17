"""Exact bounds for a class of sparse folding histories, and two separate obstructions."""
import json
from fractions import Fraction as F
from math import ceil
from pathlib import Path

HERE=Path(__file__).resolve().parent


def exp_upper(x):
    assert 0<=x<100
    y=F(ceil(x*10**7),10**7)
    s=v=F(1)
    for j in range(1,121):
        v=v*y/j
        s+=v
    return s+v*y/(121-y)


def energy_factor():
    q=2**32-99
    r=F(2509,2500)
    a=lambda j:sum(r**(j*x*x) for x in range(-16,16))/32
    rate=(F(2**32,q))**4*a(1)**6*a(2)**18/r**5408
    assert rate*27<1
    return rate


def counts(limit):
    w=12*512*16**128+1
    assert 27**3072>2**2000*w**limit


def rare():
    q=2**32-99
    assert 6*128*8*12==73728
    assert 16700000-12288*7>=5408*3072
    rate=energy_factor()
    counts(24)
    assert 2*q*(F(q,2**64))**2< F(1,2**31)
    assert 8*512*128*F(1,2**31)<F(1,2)
    assert F(2,2**2000)<F(1,2**1998)
    assert (1+q//2+16*(32**6-1)//31)<3*32**6
    logical=24*2*128*256+12*128*(6*256+4)
    total=16700000+logical*7//4+2*24576
    assert total==23641184
    assert 8*31*32<q//2
    cv=json.loads((HERE.parent/'results/bounds.json').read_text())['128']['rational']
    assert F(cv['alpha'])>=F(12,25) and F(cv['excess'])<=F(91,100000)
    energy=F(3102821,100000)*total/776026197
    t=F(51,50)
    L=7*(7*128*256//4)+256
    x=F(31,128)*((t**32+t**(-32))/2-1)*L/1024
    encoding=32768*(t**(-2016)+t**(-2081))*F(25,12)**8*exp_upper(x)
    assert encoding<F(1,40)
    p=1-energy-encoding
    assert p>F(297,10000)
    assert p*(1-F(1,2**79))>F(29,1000)
    assert F(971,1000)**4096+F(1,2**999)<F(1,2**170)
    return dict(max_active=24,setup_uniform_bad_mass_bits=2000,setup_iid_bad_mass_bits=999,
                per_group_factor_upper_ppm=ceil(rate*10**6),source_energy_upper=total,
                energy_failure_ppm=ceil(energy*10**6),encoding_failure_ppm=ceil(encoding*10**6),
                pass_lower_ppm=int(p*10**6),one_shot_lower_milli=29,
                joint_class_and_exhaustion_bits=170)


def original():
    d=12902400
    gap=4*31*d-1457283367
    assert gap==142614233
    odds=F(3*gap,2*d)
    term=s=F(1)
    for k in range(1,80):
        term*=odds/k
        s+=term
    upper=F(25,12)**4/s
    assert upper<F(13,10**7)
    assert 4096*upper<F(1,200)
    return dict(gap=gap,per_trial_upper_trillionths=ceil(upper*10**12),
                all_4096_success_upper_ppm=ceil(4096*upper*10**6))


if __name__=='__main__':
    if not __debug__:
        raise ValueError("No Python optimization")
    print(json.dumps(dict(sparse_class=rare(),original=original()),indent=2))
