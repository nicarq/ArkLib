"""Admissible quotient windows, low vertices and exact finite charges."""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import hashlib,json,re
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
q=2**32-99

def profile():
    raw=json.loads((ROOT/'witness/input/fp32_dense.aks').read_bytes())
    def group(v):return v['params']['groups']['entries'][0]
    sched,=[x['schedule'] for x in raw['rows'] if group(x['schedule']['root'])['profile']['group']['num_vars']==30]
    params=[group(x) for x in [sched['root']]+sched['recursive_folds'][:3]]
    assert [(v['profile']['blocks']['live_blocks'],v['profile']['blocks']['positions_per_block']) for v in params]==[(1024,512),(110,256),(30,1024),(12,512)]
    assert [p['opening']['fold_challenge_config'] for p in params]==[dict(count_pm1=31,count_pm2=k) for k in (10,0,0,0)]
    assert [p['opening']['opening_method']['SubringCoefficientPacking']['challenge_subring_dimension'] for p in params[:2]]==[64,128]
    assert comb(128,31).bit_length()==99
    assert q%8==5 and pow(q,64,256)==1 and pow(q,32,256)!=1
    assert comb(30,15)<2**30
    assert '25d87ba68bde9f4a85ac986f5487b2e7b7db2699' in (HERE/'types.snapshot').read_text()

def sample():
    def op(v):return len(v).to_bytes(8,'little')+v
    v=[(b'domain',b'akita/commitment/public-field-stream'),(b'derivation',b'shake256-paged-v1'),
       (b'page_field_elements',(4096).to_bytes(8,'little')),(b'seed',bytes([31])*32),
       (b'field',q.to_bytes(32,'big')),(b'page',bytes(8))]
    x=hashlib.shake_256(b''.join(op(a)+op(b) for a,b in v)).digest(32)
    src=(ROOT/'independent/sources/akita-types/src/proof/setup/range.rs').read_text()
    body=src.split('fn first_stream_bytes_are_frozen()')[1].split('assert_eq!(')[1].split(']')[0]
    assert x==bytes(map(int,re.findall('[0-9]+',body)))
    assert all(int.from_bytes(x[j:j+4],'little')<q for j in range(0,32,4))
    assert F(1,2**32)/(1-F(99,2**32))==F(1,q)
    return x.hex()

def count(row,low):
    def at(j):return 3*j-512*row
    assert all(0<=at(j)<510 for j in low)
    return [[sum(((at(j)>>a)&1)==v for j in low) for v in [0,1]] for a in range(9)]

def tiles():
    out=[]
    for row in (0,3,4,5):
        start=512*row
        triples=[]
        for z in range(start,start+512,8):
            js=[i//3 for i in range(z,z+6) if i%3==0]
            assert len(js)==2
            triples.extend(js)
        assert len(set(triples))==128
        for j in triples:
            assert j<192 or j>=432
            assert 15808+16*128<=min(b*1024+j for b in (range(18,23) if j<448 else range(17,22)))
            assert 15808+60*128>max(b*1024+j for b in (range(18,23) if j<448 else range(17,22)))
        out.extend(triples)
    assert len(set(out))==512
    return len(out)

def report():
    profile()
    reserve=[r for r in range(16,60) if 448<=(15808+128*r)%1024<=832]
    assert len(reserve)==24
    assert {2*r for r in reserve}.isdisjoint({43*i for i in range(4,60)})
    for r in reserve:
        assert 32<=2*r<120
        assert all((15808+128*r+h)%1024>340 for h in range(128))
    variable={(20*1024+j-15808)//128 for j in range(171,341)}
    assert variable=={37,38,39} and variable.isdisjoint(reserve)
    for v in range(17):
        k=(v+7)//8
        assert k<=2 and v*16<=128*k and 128*(k+7)<=16*(v+63)
    p1=[]
    for k in range(3):
        window=[j for j in range(171,341) if j<224 or k<=j%16<k+7]
        p1.append(count(1,window))
    p2=count(2,range(432,512))
    assert min(x for m in p1 for a in m for x in a)==38
    assert p2[8]==[0,80] and min(x for a in p2[:8] for x in a)==37
    density=F(2**32,q)**(3*2048)
    assert density<F(1001,1000)
    miss=F(comb(30,15),2**30)+F(comb(111,31),2**98)
    assert miss**24<F(1,2**64)
    return dict(stream=sample(),reserve=reserve,block20=sorted(variable),triples=tiles(),
                p1=p1,p2=p2,bad_one=str(miss),all_bad_bits=64)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('requires assertions')
    print(json.dumps(report(),indent=1))
