"""Regenerate earlier six-row upper bounds with a uniform row-8 seed test."""
import eight as z
from pathlib import Path
from fractions import Fraction as F
import json
from math import ceil
from six import up,root,transfer,pow2,expu,bits,mgf
m=z.m
old=json.loads((Path(m.__file__).parent/'bounds.json').read_text())

def compare(n,limit,groups=0,loss=0):
    total=z.PRE+m.ENDCHARGE
    for row in old['selected']['rows']:
        h,mode,e=row['h'],row['mode'],row['endpoint_bits']
        x,_,_=m.WEIGHTS[h]
        prev=0
        for b,i,_,_ in row['bands']:
            mass=pow2(-prev)
            if b>0:prev=b
            else:mass=min(mass,m.r.p.challenge_mass(-b))
            t,baseline,v=m.moment(b,h,mode,i)
            u=t*100/x
            v*=root((z.capped(u)/m.clipped(u,True))**(4*x),100)
            gap=limit-baseline
            if groups:
                gap-=m.MEAN
                v*=pow2(loss)*root(mgf(54,t*groups),groups)
            charge=transfer(up(v*expu(-t*gap)))*mass*pow2(-e)*n
            total+=charge
    if groups:total+=F(971,1000)**4096+pow2(-237)+pow2(-200)+pow2(-204)
    return dict(limit=limit,attempts=n,groups=groups,loss=loss,bits=bits(total),
                millionths=ceil(total*2**170*10**6))
def report():
    tests=[]
    for name in ('selected','histogram'):
        v=old[name]
        tests.append(compare(v['attempts'],v['limit']))
    for v in old['conditional']:
        tests.append(compare(v['attempts'],v['limit'],v['groups'],v['loss']))
    return tests
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    print(json.dumps(report(),indent=1))
