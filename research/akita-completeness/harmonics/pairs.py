import csv
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

K=509440000000
MAX_MEAN=496000000000
SD=1250000000
EPS=F(9999,10**6)
C=F(1,40)

def verify():
    assert K==F(995,1000)*512*10**9
    assert F(199,200)**4096+EPS< F(1,100)
    assert 200/(199*EPS)<=101
    assert F(MAX_MEAN,K)<=1-C and F(SD,K)**2<=EPS*C*C
    assert F(SD,K)<=F(249,100000)
    planes=[{171*(j-d)%512 for d in range(3)} for j in range(512)]
    counts=Counter()
    for i,x in enumerate(planes):
        for j,y in enumerate(planes):
            overlap=len(x & y)
            assert overlap==max(0,3-min((i-j)%512,(j-i)%512))
            counts[overlap]+=1
    assert counts=={3:512,2:1024,1:1024,0:259584}
    with (Path(__file__).resolve().parent/"six.tsv").open() as f:
        rows=list(csv.DictReader(f,delimiter="\t"))
    assert len(rows)==len({r["case"] for r in rows})==13
    print("case\tfixed\tpenalty\tone_prefix_cost\tgap_to_mean_threshold")
    for rec in rows:
        a,b=int(rec["fixed"]),int(rec["penalty"])
        price=a+101*b
        gap=MAX_MEAN-price
        assert min(a,b,gap)>=0
        print(rec["case"],a,b,price,gap,sep="\t")

if __name__=="__main__":
    verify()
