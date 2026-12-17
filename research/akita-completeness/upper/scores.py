import csv
from hashlib import sha256
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"shifts"))
from histories_check import (CASES,EXTRA,MIXED,FULL,check_t1,check_openings,counts,
                             energy,offered,optimal,readout,support)
sys.path.insert(0,str(HERE.parent/"digits"))

def table(filename):
    with (HERE.parent/"shifts"/filename).open() as f:
        return {row["case"]:row for row in csv.DictReader(f,delimiter="\t")}

def all_supports(name):
    a = memoryview(Path(name+".source").read_bytes()).cast("b")
    assert len(a)==30*1024*128
    bounds = [0]*512
    masks = memoryview(Path("masks").read_bytes()).cast("b")[-3840:]
    traces = [0]*512
    for b in range(30):
        m = masks[b*128:(b+1)*128]
        counts4 = [sum(abs(v) for v in m[k::4]) for k in range(4)]
        assert sum(counts4)==31
        for r in range(512):
            i = (b*1024+r)*128
            u = [sum(v*v for k in (i,i+65536) for v in a[k+t:k+128:4]) for t in range(4)]
            bounds[r]+=31*(2*sum(u)-min(u))
            traces[r]+=sum(counts4[k]*(2*sum(u)-u[-k%4]) for k in range(4))
    assert all(0<=a<=b for a,b in zip(traces,bounds))
    return [53*t for t in bounds]

def certified_caps(name,v):
    data = Path(name+".cert").read_bytes()
    rows = [list(map(int,row.split())) for row in data.splitlines()]
    assert len(rows)==512
    assert sorted((3*r+2)%512 for r in range(512))==list(range(512))
    hardest = max(rows,key=lambda row:row[1])
    all_shifts = all_supports(name)
    flat_count = sum(x<=29760000 for x in all_shifts)
    better = 0
    fixed,shape,adjacent,simple = v.copy(),v.copy(),v.copy(),v.copy()
    for r,(index,cost,q,x,y,h) in enumerate(rows):
        assert index==r and 0<=cost<=72000000
        assert [x,y,h]==[v[3*r+i]+v[3*(r+512)+i] for i in range(3)]
        assert 126976*h<=3*q+37531648 and 2621440*h<=55*q+49152*y
        cap = 240000*(cost+52000000)//1000000
        assert q<=cap<=29760000 and q<=all_shifts[r]
        better+=all_shifts[r]<cap
        simple[3*r+2] = min(28672,(3*all_shifts[r]+37531648)//126976,
                            (55*all_shifts[r]+49152*y)//2621440)
        assert simple[3*r+2]>=h
        simple[3*(r+512)+2] = 0
        flat = (3*cap+37531648)//126976
        coupled = min(flat,(55*cap+49152*y)//2621440)
        assert h<=coupled<=flat<=998
        for output,charge in ((fixed,998),(shape,flat),(adjacent,coupled)):
            output[3*r+2] = charge
            output[3*(r+512)+2] = 0
    return (fixed,shape,adjacent,simple),(flat_count,better),(*hardest[:2],max(row[2] for row in rows),
                                  max(row[5] for row in rows)),sha256(data).hexdigest()

def run(path):
    prev,hashes = table("results.tsv"),table("hashes.tsv")
    digest = ["case\tall_pairs_sha256"]
    print("case\tpeak_pair\tlog_cost_millionths\tmax_raw\tmax_high\toriginal\tflat_998\tshape\tcoupled\tfull_coupled\tlight_pairs\tlower_raw_cap\tmoment_only")
    for name in (*CASES,*EXTRA):
        root = support(name)
        _,live,regular = check_t1(name,root)
        groups = counts(regular)
        fingerprint,v = energy(name)
        charges,_,_,source,basis = readout(name)
        check_openings(name,live,charges)
        assert [fingerprint,source,basis]==[hashes[name][s] for s in ("witness","source","opening_basis")]
        v[3072:3312] = charges
        versions,light,peak,sha = certified_caps(name,v)
        original = int(prev[name]["mixed_score"])
        eligible = offered(name,root,MIXED)
        scores = [optimal(a,groups,eligible)[2] for a in versions]
        alt = optimal(versions[2],groups,offered(name,root,FULL))[2]
        assert original<=scores[2]<=scores[1]<=scores[0]<=MIXED.score
        assert int(prev[name]["full_score"])<=alt
        print(name,*peak,original,*scores[:3],alt,*light,scores[3],sep="\t",flush=True)
        digest.append(name+"\t"+sha)
    path.write_text("\n".join(digest)+"\n")

if __name__=="__main__":
    run(Path(sys.argv[1]))
