"""A lower bound in the independent reference model, with the same full-grid lift."""
from fractions import Fraction as F
from pathlib import Path
import json
def report():
    data=json.loads((Path(__file__).resolve().parent/'bounds.json').read_text())
    def moments(v):
        mu=F(sum(v),len(v))
        return mu,sum((x-mu)**2 for x in v)/len(v)
    lo,w=moments([x*x for x in range(-16,16)])
    hi,z=moments([0,1,1,4])
    mean=54*224*(6*lo+hi)
    variance=54*416*(6*w+z)
    assert mean==6223392 and variance==792883728
    out=[]
    for kind in ('selected','histogram'):
        limit=24950000-1300000-49152-data[kind]['limit']
        assert limit<mean
        lower=1-variance/(variance+(mean-limit)**2)-F(54*128*99,2**32)
        out.append(dict(kind=kind,cutoff=limit,lower_per_million=int(lower*10**6)))
    assert out[0]['lower_per_million']>929000
    assert out[1]['lower_per_million']>776000
    return dict(mean_grid=int(mean),variance_grid=int(variance),independent_reference=out)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    print(json.dumps(report(),indent=1))
