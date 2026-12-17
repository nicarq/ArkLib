"""Coordinates in the shared setup are in R128 units unless named big (R2048)."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
import json, sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'carry'))
from blocks import maps
from bounds import Q,geometry

T_START=3312
SLICES=tuple(110*i//4 for i in range(5))
BIG_T0={43*r for r in range(4,60)}
BIG_P={2*r for r in range(4,60)}
ROWS=tuple(range(16,23))

@lru_cache(None)
def slots():
    geometry()
    _,_,t=maps()
    assert all(t[b]==[4+(b-16)*8,13+(b-16)*8] for b in ROWS)
    s,=[item['schedule'] for item in json.loads((ROOT/'witness/input/fp32_dense.aks').read_text())['rows']
        if item['schedule']['root']['input_witness_len']==2**30]
    levels=[s['root']]+s['recursive_folds'][:3]
    for i,l in enumerate(levels):
        p=l['params']
        g,=p['groups']['entries']
        a=g['profile']
        assert p['ring_relation_mode']==('QuotientLift' if i<2 else 'ReducedEvaluation')
        assert p['payload_mode']=='Compressed' and p['witness_chunk']['num_chunks']==1
        assert a['outer_slice_count']==[8,4,1,1][i]
        for mat,width,rank,deg in ((a['outer']['matrix'],[11264,1792,2400,672],[1,1,2,2],[256,256,128,128]),
                                   (p['open_matrix'],[11264,1760,240,84],[1,1,2,2],[256,256,128,128])):
            assert mat['input_width']==width[i] and mat['output_rank']==rank[i] and mat['sis_table_key']['ring_dimension']==deg[i]
    assert 16768+1024*11==109*256+128
    assert divmod(levels[0]['output_witness_len'],2048)==(109*256+194,1664)
    assert 15808+110*128==29*1024+192
    assert levels[1]['output_witness_len']==(29*1024+840)*128
    assert 192+(4*128+2048+4*256+256)*8//128==432
    assert 432+32*(1024+256)//128+2*128*8//128+32*(128+128)//128+2*64*8//128==840
    assert max(BIG_T0)<2560 and min(BIG_T0)>max(BIG_P)
    assert SLICES==(0,27,55,82,110)
    for r in range(4,60):
        assert divmod(6*43*r,256)==(r,2*r)
    groups={}
    for b in range(256,1024):
        h,k=divmod(16768+11*b,256)
        if k>=120 and k+11<=256 and 11*(b%128)>=264:
            groups.setdefault(h,[]).append(b)
    return groups

def plane(i,d):
    return divmod(T_START+8*i+d,512)

def placements():
    ids=list(range(160,230))
    good=[i for i in ids if plane(i,0)[0]==9]
    assert good==list(range(162,226))
    assert [plane(i,d) for i in good for d in range(8)]==[(9,j) for j in range(512)]
    windows=[i for i in ids if i+64<=230 and
             len({plane(j,d)[1] for j in range(i,i+64) for d in range(8)})==512]
    freq=Counter(plane(i,d)[1] for i in ids for d in range(8))
    assert all(freq[j]==1+int(j<32 or j>=496) for j in range(512))
    assert windows==list(range(160,167))
    return dict(full_row=good,first_indices_of_covers=windows,
        duplicate_positions=[j for j,v in freq.items() if v==2],
        target_per_A2_row=[sum(i%10==a for i in good) for a in range(10)])

def slot(b,j):
    return b*1024+j-15808

def window(a,b):
    def enabled(j):
        big=64*a+j//16
        return (big>=32 and big not in BIG_T0 and big not in BIG_P and
                (a!=1 or big<120) and slot(b,j)<60*128)
    J=[j for j in range(1024) if enabled(j)]
    members=set(J)
    assert all(j^1 in members for j in J)
    assert all(j//16*16+h in members for j in J for h in range(16))
    assert a>0 or min(J)>=512
    return J

def overlap(a,b,J):
    xs={slot(b,j):j for j in J}
    varying={x//128 for x in xs}
    assert min(varying)>=4 and max(varying)<60
    affected=[]
    edges={}
    for lo,hi in zip(SLICES,SLICES[1:]):
        if varying.intersection(range(lo,hi)):affected.append(lo)
        for j in J:
            idx=lo*128+1024*a+j
            if 1024*a+j>=3584 or idx>=hi*128:continue
            if idx in xs:
                delta=xs[idx]-j
                assert delta%128==64
                edges.setdefault((lo,delta),set()).add(j)
    assert len(affected)<=2 and len(edges)<=1
    delta=next(iter(edges))[1] if edges else 0
    members=set(J)
    for j in J:
        if edges and j in next(iter(edges.values())):
            assert (j+delta)^1 in members
            assert (j+delta)//16!=j//16
            assert ((j+delta)//16>j//16)==(delta>0)
            assert (j+delta)//2!=j//2
            assert ((j+delta)//2>j//2)==(delta>0)
    return affected,delta

def costs(a,b,other,both=False):
    J=window(a,b)
    touched,delta=overlap(a,b,J)
    big={a*64+j//16 for j in J}
    assert all(128*4<=slot(b,j)<60*128 for j in J)
    xused={2*(slot(b,j)//128) for j in J}
    varying_B=bool(delta)
    changing_A=bool(set(J).intersection(range(224,352)))
    changed=dict(F0=256,A1=2048*int(changing_A),B1=(2048 if a else 1024),D1=(512 if a else 256),
                 F1=256*int(min(xused)<16),multiplier=128 if both else 64,B1dual=512*int(varying_B))
    t1=other+1 if big.intersection(range(120,256)) else 0
    a1=bool(t1)
    d1=int(min(big)<220)
    b1=int(min(big)<224)
    project_first=not both and not t1
    fixed=dict(A2=29*(64 if project_first else 128),T1=t1*(2048 if both else 1024),
               A1=2048*int(a1),B1=512*(4*b1-int(varying_B)),D1=512*d1,
               B0=8*512*int(max(big)>=264))
    pivot_bits=4 if both else 8
    report=dict(a=a,b=b,pivot_bits=pivot_bits,columns=len(J),slices=touched,shift=delta,guesses=changed,space=fixed)
    report['slack']=512*len(J)-32*sum(changed.values())-pivot_bits*sum(fixed.values())
    return report

def report(other):
    groups=slots()
    cases=[costs(a,b,other,both) for a in range(10) for b in ROWS for both in (False,True)]
    return dict(other=other,groups=groups,placements=placements(),cases=cases,
            margin=min(x['slack'] for x in cases))

