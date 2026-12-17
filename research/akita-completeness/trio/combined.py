"""Conditional joint budgets for all remaining energy, including the top plane."""
import json
from functools import lru_cache
import certificate as c
import response as r
from fractions import Fraction as F
from math import ceil

@lru_cache(None)
def reference(s):
    def top(w):
        return sum(c.expu(w*s*(i*i-F(3,2))) for i in [0,1,1,2])/4
    per_ring=c.up(c.mgf(1,s)*top(1)**32*top(2)**96)
    return c.up(per_ring**81)

def evaluate(data,h,k,loss):
    room=24950000-h-49152-14200000-81*224*F(1029,2)
    total=c.transfer(c.pow2(-220)+4*c.DENS*c.cap(2))
    for rec in data['classes']:
        prev=0
        for row in rec['bands']:
            t=F(row['tilt']*(82 if rec['strong'] else 76),10**8)
            s=t*k
            b=row['band']
            m=c.pow2(-prev)
            if b>0:prev=b
            else:m=min(m,r.p.challenge_mass(-b))
            z=c.pow2(loss-row['uniform_bits'])*c.root(reference(s),k)*c.expu(-t*room)
            total+=c.pow2(-rec['endpoint_bits'])*m*c.transfer(z)*4096
    union=total+F(971,1000)**4096+c.pow2(-237)+c.pow2(-200)+c.pow2(-204)
    return dict(high=h,groups=k,extra_bits=loss,excess_bits=c.bits(total),
                exhaustion_bits=c.bits(union),millionths_of_target=ceil(union*2**170*10**6))
def report():
    data=json.loads((c.ROOT/'trio/response.json').read_text())
    configs=[(1300000,1,0),(1300000,1,1),(1300000,1,2),(1300000,2,0),(1200000,2,0),(1200000,2,4)]
    rows=[evaluate(data,*x) for x in configs]
    assert rows[0]['exhaustion_bits']>=170
    return rows
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    print(json.dumps(report(),indent=1))
