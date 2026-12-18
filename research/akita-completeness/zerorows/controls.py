from collections import Counter, defaultdict
from fractions import Fraction as F
from math import ceil, comb, isqrt
from geometry import ROOT, anchors, front, images, free_columns
import json


def cyclic(word,shift):
    return ((word<<shift)|(word>>(128-shift)))&((1<<128)-1)


def dimension(word):
    basis={}
    for k in range(128):
        v=cyclic(word,k)
        while v:
            p=v.bit_length()
            if p not in basis:
                basis[p]=v
                break
            v^=basis[p]
    return 128-len(basis)


def support():
    counts=Counter(dimension(m) for m in range(1,256))
    assert max(counts)==7 and counts[7]==1
    assert sum(comb(128,j) for j in range(8))==100224990433
    run=(1<<31)-1
    assert run.bit_count()==31 and (run^cyclic(run,1)).bit_count()==2
    print("Kernel dimensions over F2 for all 255 filters",sorted(counts.items()))
    print("The first colex support fails the weight test for the adjacent sum.")
    single=Counter((a-b)%16 for a in range(-4,4) for b in range(-4,4))
    same=Counter((a-a)%16 for a in range(-4,4))
    assert len(same)==1 and max(single.values())==8
    assert (2**32-99)%16!=0
    print("Reusing a digit collapses a difference. Reducing via q can also change its residue.")


def addresses():
    reads=defaultdict(set)
    for i in range(1024):
        for g in range(8):
            for d in range(11):
                s=16768+11*i+(11*g+d)//8
                reads[s%256].add((i,g))
    data=defaultdict(list)
    for j in range(256):
        for plane in range(3):
            for cell in range(16):
                b,k=divmod(48*j+16*plane+cell,1024)
                data[k%512].append((b,k//512,j,plane))
    matched=Counter()
    high_zero=Counter()
    for r,items in data.items():
        assert len(items)==24
        excluded={b for b,i,j,d in items if 128<=j<195}
        low=[(b,i) for b,i,j,d in items if not d and b not in excluded]
        n=min(sum(i==side for b,i in low) for side in (0,1))
        matched[n]+=1
        selected={b for b,i in front(r)}
        cols=[j for b,i,j,d in items if b in selected]
        assert len(selected)==2*n and len(cols)==4*n
        for b,i,j,d in items:
            if b not in selected or d:
                continue
            others=set().union(*(reads[x] for x in cols if x!=j))
            required={(a,g) for x,a,g in anchors(j)}
            assert required<=reads[j] and not required&others
            for x,a,g in anchors(j):
                start=8*(256*x+j-16768)-88*a-11*g
                assert 0<=start and start+7<=9
        selected_rows,mates=images(r)
        physical={(u-15808)//128 for u in range(r,30720,512) if 15808<=u<29696}
        assert set(selected_rows)|set(mates)<=physical
        assert len(physical)==28-(r<448)
        high_zero[len(physical.intersection(set(range(60))-{1,*range(33,58)}))]+=1
    assert matched=={2:96,3:416} and min(high_zero)==7
    assert len(free_columns())==598
    print("Native-address scan, matched low cells on each side",sorted(matched.items()))
    print("Zero rows by high position on the sparse example",sorted(high_zero.items()))


def ceilroot(n,k):
    if k==2:
        return isqrt(n-1)+1
    assert k==4
    return isqrt(isqrt(n-1))+1


def rounded(zeros):
    total=0
    for middle in range(512):
        j=(3*middle+1)%512
        high=(middle-171)%512
        two=middle<144 and (middle%48)<32
        assert two==(len(front(middle))==4)
        mu,m2,m4=(405,531000,946*10**9) if two else (290,429000,597*10**9)
        cells=28-int(high<448)
        spectral=111200+(cells-16-zeros)*9735
        inputs=224*(8*83+(7-(high>=448))*47)
        for p in (high,high+512):
            if p<840:
                inputs+=224 if 432<=p<752 or 768<=p<832 else 14336
        z=ceil(F(171*(spectral+8*inputs),10**6))
        d=ceil(F(1465*(16128+(28-zeros)*175),10**6))
        second=(ceilroot(m2,2)+z+d)**2
        fourth=(ceilroot(m4,4)+2*z+d)**4
        f=296808632440+6*314704*second+4*8241600*(mu+d)+fourth+30000
        opening=j<240 and not (96<=j<120)
        if opening:
            n=157353
            f+=ceil(F(ceilroot(f,4)**3,250))+6*n*(314705+second)+8*n*397*(mu+d+1)+3*n*n
        cost=(2005 if j<32 else 1935 if j<80 else 3542 if 96<=j<120 else
              867 if j<240 else 896 if j<272 else 859)*10**6
        total+=F(cost*f,(2000 if opening else 1900)**4)
    variable=F(200,199)*F(7,2500)*F(1057,1000)*total/(509440000000-F(18,25)*512338400688)
    print("Coarser independent charge in ppm",zeros,181+ceil(variable*10**6))
    assert 181+ceil(variable*10**6)<10000


def references():
    records=json.loads((ROOT/"zerorows/graph.json").read_text())
    assert len(records)==9 and len({d["snapshot"] for d in records})==1
    for row in records:
        assert row["route"]=="matched_claim"
        assert row["source_url"]=="https://eprint.iacr.org/"+row["id"]
        assert row["snapshot"] in row["page_url"] and "#page=" in row["page_url"]
        assert len(bytes.fromhex(row["pdf_sha256"]))==32
    assert len(set(row["id"] for row in records))==9
    print("IACR Graphify records",len(records))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    support()
    addresses()
    rounded(0)
    rounded(7)
    references()
