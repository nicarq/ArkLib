from fractions import Fraction as F
from math import comb
import json

from cost import CORE, HERE, SCALE, WIDE, bits
from profiles import evaluate, price

def schedule():
    data = json.loads((HERE.parent/"witness/input/fp32_dense.aks").read_text())
    row, = [r["schedule"] for r in data["rows"]
            if r["schedule"]["root"]["input_witness_len"]==2**30]
    params = row["recursive_folds"][1]["params"]
    group, = params["groups"]["entries"]
    assert params["witness_chunk"]["num_chunks"]==1
    assert group["opening"]["fold_challenge_config"]=={"count_pm1":31,"count_pm2":0}
    assert group["opening"]["num_digits_fold"]==3 and group["opening"]["log_basis_open"]==4
    assert group["profile"]["blocks"]["positions_per_block"]==1024
    assert group["profile"]["blocks"]["live_blocks"]==30
    assert (comb(128,31)<<31).bit_length()-1==129

def stress():
    x = -136
    digits = []
    for _ in range(3):
        v = (x+8)%16-8
        digits.append(v)
        x = (x-v)//16
    assert x==0 and digits==[-8,-8,0]
    z = [224*v*v for v in digits]*1024
    assert all(sum(z[j::512])==57344 for j in range(512))
    assert 512*price(57344)>SCALE
    assert all(evaluate(plan,z+[0]*3072)>SCALE for plan in (CORE,WIDE))

def count():
    letters = 1911+2184+1
    assert letters==4096
    print("exceptions\tpatterns\tjoint_bits")
    for t in range(6):
        patterns = letters*sum(comb(128,i)*(letters-1)**i for i in range(t+1))
        mass = F(1024*patterns,2**129)*F(1000,995)
        exponent = bits(mass)
        assert mass<F(1,2**exponent)
        print(t,patterns,exponent,sep="\t")

if __name__=="__main__":
    schedule()
    stress()
    count()
