from fractions import Fraction as F
from math import comb
import json

from moments import HERE, bits

def plan():
    data = json.loads((HERE.parent/"witness/input/fp32_dense.aks").read_text())
    schedule, = [row["schedule"] for row in data["rows"]
                 if row["schedule"]["root"]["input_witness_len"]==2**30]
    stages = [schedule["root"],*schedule["recursive_folds"]]
    for i,(level,source,d,sites,planes) in enumerate(zip(stages,
            (64,4,16,16),(64,128,128,128),(2560,256,1024,512),(4,2,2,2))):
        params = level["params"]
        group, = params["groups"]["entries"]
        opening = group["opening"]
        config = opening["fold_challenge_config"]
        a,b = config["count_pm1"],config["count_pm2"]
        assert (a,b)==(31,10 if i==0 else 0)
        assert params["witness_chunk"]["num_chunks"]==1
        dim = opening["opening_method"]
        assert (dim=="EvaluationTrace" if i>=2 else
                dim["SubringCoefficientPacking"]["challenge_subring_dimension"]==d)
        blocks = group["profile"]["blocks"]
        assert sites==blocks["positions_per_block"]*(5 if i==0 else 1)
        assert opening["num_digits_fold"]>=planes
        masks = comb(d,a)*comb(d-a,b)*2**(a+b)
        k = masks.bit_length()-1
        shift = source.bit_length()-1
        width = (4 if b else 3)
        assert shift+width <= planes*opening["log_basis_open"]
        yield i,d,sites,k,width

def by_stage():
    costs = (F(1000,995),F(1000,995),F(1000,995),F(4096))
    for i,d,n,k,w in plan():
        for t in (0,2,4,8,12):
            letters = 2**w
            count = letters*sum(comb(d,j)*(letters-1)**j for j in range(t+1))
            mass = min(F(1),costs[i]*F(n*count,2**k))
            yield f"L{i}",w,t,bits(mass)

def mixed():
    for t in (0,2,4,8,12,16):
        for letters in (16,256):
            count = letters*sum(comb(128,j)*(letters-1)**j for j in range(t+1))
            projected = 8*sum(comb(128,j)*7**j for j in range(t+1))
            mass = min(F(1),F(1000,995)*F(1024*min(count,projected),2**129))
            yield ("L2_first_if_c_le_1" if letters==16 else "L2_first_two"),letters.bit_length()-1,t,bits(mass)

if __name__=="__main__":
    print("projection\tbits_per_site\texceptions\tprobability_bits")
    for record in (*by_stage(),*mixed()):
        print(*record,sep="\t")
