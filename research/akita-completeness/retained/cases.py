import csv
import json
from pathlib import Path
import sys

from charges import HERE,FULL,MIXED,IMAGE,LOW,BASE,kind
from layout import prefix_support,labels
from choice import optimal
from results import energy,CASES,segments
from histories import readout,split_score,separate_scores

def measure(v,counts,chosen):
    cells = [x for x in v]
    for r,g in segments():
        if counts[r]>=2:
            for i in g:
                cells[3*i] = LOW
    for u in chosen:
        i = 3312+8*u
        cells[i:i+8] = [IMAGE]*8
    cells[5712:5904] = [224]*192
    assert all(i in chosen for b in (12,13,*range(16,23)) for i in range(10*b,10*b+10))
    inside,outside = split_score(cells,counts)
    images,responses = separate_scores(cells,counts)
    original = 5*inside+2*outside
    weights = [5]*240+[2]*272
    v2 = sum(w*max(0,sum(cells[j::512])-BASE[kind(j)])**2 for j,w in enumerate(weights))
    assert original==v2
    after = 0
    for j in range(512):
        x = sum(v[3312+8*u+d]-IMAGE for u in range(300) if u not in chosen
                for d in (j%8,) if (3312+8*u+d)%512==j)
        after += weights[j]*max(0,x-250)**2
    assert after==images
    return original,images,responses

def run(output):
    sys.path.insert(0,str(HERE.parent/"digits"))
    old = {r["case"]:r for r in csv.DictReader((HERE.parent/"excess/results.tsv").open(),delimiter="\t")}
    profiles = json.loads((HERE.parent/"reference/profiles.json").read_text())
    print("case\tmixed_count\tmixed_score\tmixed_images\tfull_count\tfull_score\tfull_images\tresponses")
    decisions = ["case\tbase90\tmixed_min\tmixed_blocks\tfull_min\tfull_blocks"]
    for case in CASES:
        digest,v = energy(case)
        assert profiles[case]["sha256"]==digest
        counts = list(map(int,Path(case+".counts").read_text().split()))
        charges,ranks,noise,raw,proof = readout(case)
        before = old[case]
        assert [raw,proof]==[before["source_sha256"],before["basis_sha256"]]
        assert ranks==[int(before[k]) for k in ("projected","constant","capped")]
        assert noise==int(before["four_times_noise"])
        v[3072:3312] = charges
        args = []
        decision = [case,before["split_score"]]
        for model in (MIXED,FULL):
            chosen = labels(prefix_support(case),model)
            total,images,responses = measure(v,counts,chosen)
            assert responses==int(before["response_score"])
            base,fixed,best,used = optimal(v,counts,chosen)
            assert base==int(before["split_score"]) and fixed==total
            decision.extend((best,used))
            assert total<=model.score
            if model==MIXED:
                assert images<=18000**2 and responses<=13000**2
            args.extend((len(chosen),total,images))
        print(case,*args,responses,sep="\t",flush=True)
        decisions.append("\t".join(map(str,decision)))
    output.write_text("\n".join(decisions)+"\n")

if __name__=="__main__":
    run(Path(sys.argv[1]))
