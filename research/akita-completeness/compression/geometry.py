"""Pinned fold geometry and actual perturbation windows. Units are 128-scalar polynomials."""
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parents[1]
Q=2**32-99
WINDOWS=((0,1,272,512),(1,6,272,384))


def geometry():
    rows=json.loads((ROOT/'witness/input/fp32_dense.aks').read_text())['rows']
    r,=[x['schedule'] for x in rows if x['schedule']['root']['input_witness_len']==1<<30]
    l2,l3=r['recursive_folds'][1:3]
    p=l2['params']
    assert p['payload_mode']=='Compressed' and p['ring_relation_mode']=='ReducedEvaluation'
    g,=p['groups']['entries']
    prof=g['profile']
    a,b,d=prof['inner']['matrix'],prof['outer']['matrix'],p['open_matrix']
    a3=l3['params']['groups']['entries'][0]['profile']['inner']['matrix']
    assert prof['outer_slice_count']==1
    assert prof['blocks']['live_blocks']==30
    assert g['opening']['num_digits_open']==8 and g['opening']['log_basis_open']==4
    assert (a['input_width'],a['output_rank'])==(1024,10)
    assert (a3['input_width'],a3['output_rank'])==(512,8)
    assert (b['input_width'],b['output_rank'])==(2400,2)
    assert (d['input_width'],d['output_rank'])==(240,2)
    for m in [a['security_route']['Linf'],b['sis_table_key'],d['sis_table_key']]:
        assert m['ring_dimension']==128 and m['modulus_profile']=='Q32Offset99'
    assert l2['output_witness_len']==l3['input_witness_len']==5904*128
    assert 1024*3+30*8==3312 and 3312+30*10*8==5712
    assert 256*32//128==64 and 128*32//128==32
    assert 5712+64+64+32+32==5904
    assert divmod(5712,512)==(11,80) and divmod(5904,512)==(11,272)
    desc=[]
    for i,r,start,stop in WINDOWS:
        addresses=range(512*r+start,512*r+stop)
        assert min(addresses)>=480 and max(addresses)<4096
        assert {x//2400 for x in addresses}=={i}
        assert len({x//1024 for x in addresses})==1
        assert set(range(start,stop)).isdisjoint(range(80,272))
        bs={x%2400-272 for x in addresses}
        ss={512*k+j for k in range(4) for j in range(start,stop)}
        assert min(bs)>=0 and max(bs)<2048 and bs.isdisjoint(ss)
        desc.append(dict(b_row=i,a3_row=r,setup=[min(addresses),max(addresses)+1],
                         local=[start,stop],designated_B_digits=[min(bs),max(bs)+1],
                         free_after_A2_and_A3_if_no_prior=stop-start-30-12))
    return desc


def old_reads():
    plan=json.loads((ROOT/'reachability/plan.json').read_text())
    used=set()
    for row in plan['s1'][:3]:
        for col in row[:2]:
            used.update(range(16*col,16*col+16))
    used.update(range(16*plan['root_column'],16*plan['root_column']+16))
    for idx in [224,992]:
        j=176*(idx%128)+22*5+18
        used.update(range(j,j+2))
    for ix,row in enumerate(plan['s1']):
        x,e=row[4:6]
        used.update(range(16*x,16*x+16))
        if ix>=2:
            for block in row[2:4]:
                lo=max(110*h//4 for h in range(4) if 110*h//4<=block)
                j=128*(block-lo)+2*(e//2)
                used.update(range(j,j+2))
    return used


def after_A2():
    plan=json.loads((ROOT/'reachability/plan.json').read_text())
    return old_reads() | {1024*k+j for _,j in plan['s2'] for k in range(10)}
