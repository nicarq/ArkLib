"""Re-evaluate the challenge bands using up to twelve distinct choices of anchor."""
from proof import ROOT, F, challenge_mass, rate, t, K0
import json

def report():
    cases=json.loads((ROOT/'single/bounds.json').read_text())['cases']
    result=[]
    for case in cases:
        p=q=F()
        prev=0
        for x in case['bands']:
            if 'band' in x:
                m=n=F(1,2**prev)
                prev=x['band']
            else:
                assert prev==K0
                m=min(F(1,2**K0),challenge_mass(x['gap']))
                n=min(F(1,2**K0),12*challenge_mass(x['gap']))
            p+=rate(x['uniform'])*m
            q+=rate(x['uniform'])*n
        scale=F(1009,1000)*4096
        assert t.bits(p*scale)==case['ideal_bits_4096']
        result.append(dict(groups=case['groups'],threshold=case['u'],ideal_bits=t.bits(q*scale)))
    assert [x['ideal_bits'] for x in result]==[204,177,177,186,176]
    total=F(971,1000)**4096+sum(F(1,2**i) for i in [176,204,200,237,6906])
    assert total<F(1,2**173)
    return dict(mixed=result,maximum_excess_each=224*16**2-19152,joint_bits=173)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    print(json.dumps(report(),indent=1))
