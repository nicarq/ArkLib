"""Explicit reachable S3 with equal nonzero rows under the same ideal-tape assumptions."""
import hashlib
import json
from pathlib import Path
import sys
from struct import iter_unpack

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'independent'))
import audit
from bounds import Q, EP, SUFFIX, PER_Z, CAP


def tape():
    c = audit.read('reachability/coins.json')
    c['setup'] = {str(128*j):c['setup'][str(128*j)] for j in [341,651,36810]}
    c['signs'][3] = {str(j): 'alternate' for j in range(6,12)}
    choices = [
        (1,464,[0,1,3,4,5]),
        (7,752,[4,5,7,8,9]),
        (15,619,[1,2,3,4,5,6,7,8,9]),
        (21,235,[0,2,3,5,6,7,8,9]),
        (24,913,[0,3,4,5,6,7,8,9]),
        (29,17,[1,2,3,5,6,7,8,9]),
    ]
    cols = set()
    for b,k,selected in choices:
        scale = 2 if b in (1,7) else 1
        for j in selected:
            for t in range(128):
                if t%4 == 0 or t>=64:
                    addr = str(128*(1024*j+k)+t)
                    assert addr not in c['setup']
                    c['setup'][addr] = (0x11111111*pow(scale,-1,Q)) % Q
            idx = 3312+80*b+8*j
            cols.update(range(idx,idx+8))
    return c,cols


def verify():
    c,cols = tape()
    out,known,raw,seen = audit.replay(c)
    polys = [raw[j:j+128] for j in range(0,len(raw),128)]
    assert len(polys)==5904
    hits = [i for i,p in enumerate(polys) if any(p)]
    assert len(hits) == len(cols)+6
    assert all(polys[i]==bytes([1])*128 for i in cols)
    assert {i for i in hits if i>=3072}==cols
    assert [i//512 for i in hits[:6]]==list(range(6))
    assert polys[3072:3584] == polys[3584:4096]
    assert all(any(p) for p in (b''.join(polys[h:h+512]) for h in range(0,5904,512)))
    assert all(i%512 for i in hits)
    v = [(-1)**j for j in range(31)]
    assert all(abs(2*sum(v[:j+1])-sum(v))==1 for j in range(128))
    zcap = 6*PER_Z + 2*6*len(cols)*128
    assert len(cols) <= 480
    assert 12*1_290_000+EP+SUFFIX+zcap < CAP
    data = [x for x, in iter_unpack('<h',known)]
    z,e,t = [sum(x*x for x in data[a*128:b*128]) for a,b in [(0,1024),(1024,1108),(1108,1780)]]
    assert z<=zcap and e==0
    assert t<=12*1_290_000
    available = [[sum(i//512==h and i%512+k*512 not in seen for i in hits) for k in range(8)]
                 for h in range(12)]
    defect = 128*sum(row.count(0) for row in available)
    assert defect == 768
    charge = 13_440_000 + 3072*defect + zcap + EP + SUFFIX
    assert charge < CAP
    return dict(observed_before_L3=len(seen), unused_pivots_per_output=available,
                sum_row_defects=defect, conditional_class_cap=charge, folds=out.splitlines()[:4], live_ring_entries=len(polys),
                occupied=len(hits), fully_occupied_polynomials=len(cols),
                nonzero_physical_coefficients=sum(bool(x) for x in raw),
                per_row_occupancy=[sum(i//512==h for i in hits) for h in range(12)],
                equal_zero_based_rows=[6,7], packed_Z=z, class_Z_upper=zcap, packed_E=e, packed_T=t,
                setup_nonzero=len(c['setup']), source_digest=hashlib.sha256(raw).hexdigest(),
                known_digest=hashlib.sha256(known).hexdigest())


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    print(json.dumps(verify(), indent=2))
