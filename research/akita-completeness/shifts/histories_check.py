import csv
from pathlib import Path
import sys

from risks import HERE
from window_rows import active_rows,counts,low_cells,opening_charges,pieces,RANK_ONE
from cases import CASES,MIXED,FULL,labels,prefix_support,energy,readout,optimal
from layout import footprint

EXTRA = ("scatterRankOne","scatterEdge")

def support(name):
    if name.startswith("scatter"):
        entries = [tuple(map(int,s.split())) for s in Path(name+".root").read_text().splitlines()]
        if name=="scatterRankOne":
            assert entries==[(i,0,1) for i in RANK_ONE]
        if name=="scatterEdge":
            assert entries==[(802,0,1)]
        return {i for i,_,_ in entries}
    if name in ("constant","alternating","field"):
        return set(range(1024))
    lone = dict(single=803,left=802,right=805)
    if name in lone:
        return {lone[name]}
    assert name in ("signed","dense","zero")
    return set(range(800,806))

def check_t1(name,root):
    rows = [list(map(int,line.split())) for line in Path(name+".windows").read_text().splitlines()]
    assert [r[0] for r in rows]==list(range(109)) and all(len(r)==11 for r in rows)
    fixed = {r[0] for r in rows if r[1]}
    assert max(fixed,default=0)<=65
    old = counts({r for r in fixed if r<60})
    assert old==list(map(int,Path(name+".counts").read_text().split()))
    live,regular = active_rows(root,fixed)
    assert live=={r[0] for r in rows if r[2]}
    assert all(all(x==int(r[0] in live) for x in r[3:]) for r in rows)
    if name=="scatterEdge":
        assert pieces(100)[802]==1 and 100 in regular and 100 not in fixed
    if name=="scatterRankOne":
        assert low_cells(regular)==1024 and old==[1]+[0]*7
    return old,live,regular

def offered(name,root,plan):
    if name not in EXTRA:
        return labels(prefix_support(name),plan)
    return {10*b+a for b in plan.plan.blocks for a in range(10)
            if b>=16 or a!=0 or not (root&footprint(b))}

def check_openings(name,live,charges):
    basis = [s.split()[0] for s in Path(name+".basis").read_text().splitlines()]
    actual = opening_charges(live)
    assert len(actual)>=13
    for b,value in actual.items():
        assert basis[b]==("P" if value else "C")*128
        assert charges[8*b:8*b+8]==[value]*8
    return len(actual)*8

def records(output):
    sys.path.insert(0,str(HERE.parent/"digits"))
    old = {r["case"]:r for r in csv.DictReader((HERE.parent/"retained/choices.tsv").open(),delimiter="\t")}
    fingerprints = {r["case"]:r for r in csv.DictReader((HERE.parent/"excess/results.tsv").open(),delimiter="\t")}
    hashes = ["case\twitness\tsource\topening_basis"]
    print("case\tactive_rows\tprevious_low\toffered_low\tfixed_openings\tmixed_offered\tmixed_score\tfull_offered\tfull_score")
    for name in (*CASES,*EXTRA):
        root = support(name)
        prior,live,regular = check_t1(name,root)
        digest,v = energy(name)
        charges,_,_,source,basis = readout(name)
        assert len(charges)==240
        fixed = check_openings(name,live,charges)
        if name in fingerprints:
            assert source==fingerprints[name]["source_sha256"] and basis==fingerprints[name]["basis_sha256"]
        hashes.append("\t".join((name,digest,source,basis)))
        v[3072:3312] = charges
        n = 128*sum(x>=2 for x in prior)
        results = []
        for plan in (MIXED,FULL):
            chosen = offered(name,root,plan)
            before = optimal(v,prior,chosen)[2]
            after = optimal(v,counts(regular),chosen)[2]
            if name in old:
                assert before==int(old[name][plan.plan.name+"_min"])
            else:
                assert len(chosen)>=(177 if plan==MIXED else 231)
            assert after<=plan.score
            results.extend((len(chosen),after))
        print(name,len(live),n,low_cells(regular),fixed,*results,sep="\t",flush=True)
    output.write_text("\n".join(hashes)+"\n")

if __name__=="__main__":
    records(Path(sys.argv[1]))
