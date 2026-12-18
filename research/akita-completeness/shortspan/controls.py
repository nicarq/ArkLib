from collections import Counter
from itertools import product, combinations
from mode_bounds import DIGITS, forms, exponential, contraction, paired, COST, loss, match
from openings import GROUPS, binary_rank, shift


def incidence():
    blocks={i:(i,) for i in (*range(16),*range(64,80))}
    for k in range(16):
        for j in (1,2,3):
            a,b=k+16*j,k+128-16*j
            blocks[a]=blocks[b]=(a,b)
    assert sorted(map(len,GROUPS))==sorted(map(len,set(blocks.values())))
    assert len(blocks)==128
    special=Counter()
    for lag in range(1,128):
        shared=0
        uses=Counter()
        for t in range(128):
            x=blocks[t]
            y=blocks[(t+lag)%128]
            shared+=int(x==y)
            uses.update(set(x+y))
        assert max(uses.values())<=4
        if shared:
            special[lag]=shared
    assert special=={32:32,64:32,96:32}
    print("overlaps by nonzero lag",sorted(special.items()))


def direct():
    table=exponential(4)
    for k,l in ((4,2),(5,4),(19,27),(63,64),(64,64)):
        for f,i in ((lambda x,y:x,0),(lambda x,y:x+y,1),(lambda x,y:y-x,2)):
            value=max(sum(table[(k*f(a,b)+s*l*(d-c))%128]
                          for a,b,c,d in product(DIGITS,repeat=4)) for s in (-1,1))
            assert value==contraction(forms(k)[i],forms(l)[2],table)
        both=max(sum(table[(v*(a+b)+sign*w*(b-a))%128] for a,b in product(DIGITS,repeat=2))
                 for v,w in ((k,l),(l,k)) for sign in (-1,1))
        assert both==paired(k,l,table)
    assert paired(64,64,table)*256>contraction(forms(64)[1],forms(64)[2],table)
    print("direct digit sums including the coincident frequency-64 case")


def negative():
    assert loss(4*16+4*16)==0
    assert match(16,16)>0 and COST>0
    columns=(1,2,4,8,15)
    assert binary_rank(columns)==4 and all(binary_rank(s)==4 for s in combinations(columns,4))
    assert binary_rank([1,1])==1
    assert (1*1-1*(-1))%2==0 and (1*1-1*(-1))%4294967197==2
    print("pointwise frequency-four loss fails, five-column dependence, binary packing collision")


def offsets():
    n=8
    kernel_mass=0
    for row in range(2**n):
        cols=[shift(row,-2*j,n) for j in range(4)]
        target=tuple((row&v).bit_count()%2 for v in cols)
        kern=hits=0
        for m in range(1<<n):
            value=tuple((m&v).bit_count()%2 for v in cols)
            kern+=int(not any(value))
            hits+=int(value==target and m.bit_count()==3)
        assert hits<=kern
        kernel_mass+=kern
    prediction=sum(2**(n-binary_rank([shift(m,2*i,n) for i in range(4)])) for m in range(1<<n))
    assert kernel_mass==prediction
    print("exhaustive setup-dependent offsets, sum of kernel sizes",kernel_mass)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    incidence()
    direct()
    negative()
    offsets()
