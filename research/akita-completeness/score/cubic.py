from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"harmonics"))
from joint import (CELLS, WS, SCALE, W2, attenuation, ceildiv, errors, fourth, harmonic,
                   low_fourth, rawRoot, root4, up_sqrt)
from combine import digest, opening_inputs, read


def triple_cost(distance, row):
    assert 0 <= distance <= 4*3840
    budget = 256*max(0,245*distance-4*765*30)
    return ceildiv((42*WS)**3*27*WS*attenuation(budget,row[5]),SCALE)


def fourth_joint(low, par, row, distance):
    v = low[3]
    q = low_fourth(par)
    a, h = harmonic(row)
    cross, err, singleton = errors(row,0)
    second = min((up_sqrt(v)+up_sqrt(a))**2,v+a+2*cross)
    mixed = min(420*W2*a+err,up_sqrt(q*h))
    cubic = min(up_sqrt(q*mixed),triple_cost(distance,row))
    total = q+h+6*mixed+4*cubic+4*min(singleton,up_sqrt(h*mixed))
    return second,total


def bounds(name):
    data = Path(name+".source").read_bytes()
    opener = opening_inputs(name,data,{"opening_basis":digest(name+".basis")})
    raw, trace, harm, par, triples = [read(name+x) for x in (".bounds",".trace",".harm",".par",".trip")]
    assert all((t+7)//8==row[2] for (_,t,_),row in zip(trace,raw))
    for j in range(512):
        i,l,h = (171*(j-d)%512 for d in range(3))
        c,n = opener[j] if j<240 else (0,0)
        center = min(CELLS,ceildiv(3*raw[h][1]+37531648,126976))
        vh = 0 if center==CELLS else ceildiv(9*raw[h][2],126976**2)
        mh = rawRoot(trace[h],vh)
        v,q = fourth_joint(raw[i],par[i],harm[l],triples[i][1])
        w = fourth((up_sqrt(v)+up_sqrt(vh))**2,root4(q)+mh,raw[i][4],n)-n*n
        yield j,c+224*(80<=j<272)+9856+9632+center,harm[l][4],root4(w)
