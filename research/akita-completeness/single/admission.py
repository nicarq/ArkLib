"""L4 response variance and one-sided admission test in the filtered challenge law."""
from pathlib import Path
from fractions import Fraction as F
from math import ceil,isqrt
import sys,json
from functools import lru_cache
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'extension'))
from bounds import RATIO,S,geometry,sampler,SUFFIX

alpha=F(12,25)
diag=F(2*31*30,128*127)/alpha
cross=2*(RATIO/128)**2
assert cross<diag

@lru_cache(None)
def encoding(energy):
    r=F(10213,10000)
    L=7*57344+256
    a=((r**32+r**-32)/2-1)/(32**2*8*128)
    upper=128*(r**-2016+r**-2081)/alpha**8*(256+F(energy,L)*((1+a*L)**248-1))
    return ceil(upper*10**8)

def admission(energy,off,cross_twice=0):
    assert energy>=0 and off>=0 and cross_twice>=0
    variance=diag*off+cross*cross_twice
    gap=S-RATIO*energy
    fail=min(F(1),RATIO*energy/S)
    if gap>0:fail=min(fail,variance/(variance+gap**2))
    err=encoding(energy)
    passed=max(F(),(1-fail-F(err,10**8))*(1-F(1,2**79)))
    return dict(energy=energy,off_diagonal_squared=off+cross_twice,
        energy_fail_upper_ppm=ceil(fail*10**6),encoding_upper_1e8=err,
        pass_lower_ppm=int(passed*10**6),passes=passed>F(29,1000))

def report():
    assert geometry()==[5904,1972]
    assert sampler()['failure_bits']>=79
    cv=json.loads((ROOT/'results/bounds.json').read_text())['128']['rational']
    assert F(cv['alpha'])>=alpha and 31*(1+F(cv['excess']))<=RATIO
    ceilings=[(24900000,37000000),(24920000,30000000),(24940000,24000000),(24950000,20500000)]
    table=[admission(E,G*G) for E,G in ceilings]
    assert all(r['passes'] for r in table)
    assert admission(24200000,10**30)['passes']
    assert not admission(24950000,25_000_000**2)['passes']
    proof=json.loads((ROOT/'single/bounds.json').read_text())['cases']
    assert all(p['ideal_bits_4096']>=176 for p in proof)
    rows=[]
    for p in proof:
        u=p['u']
        high=1_300_000
        assert (11000000+1100000000+2*isqrt(11000000*1100000000)+2)<=1024*high
        rows.append(dict(groups=p['groups'],tail_threshold=u,tail_bits=p['ideal_bits_4096'],
                 old_remaining=24200000-u-high-SUFFIX,remaining=24950000-u-high-SUFFIX,
                 remaining_without_high_test=24950000-u-SUFFIX))
    retry=F(971,1000)**4096
    charge=retry+F(1,2**176)+F(1,2**207)+F(1,2**200)+F(1,2**237)+F(1,2**6906)
    assert charge<F(1,2**173)
    return dict(diagonal=str(diag),cross=str(cross),tests=table,budgets=rows,
                combined_bits=173,upper_millionths_of_limit=ceil(charge*2**173*10**6))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    print(json.dumps(report(),indent=1))
