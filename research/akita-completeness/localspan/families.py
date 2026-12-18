from collections import Counter
from limits import Q, ANCHORS, AUX, slots


def groups(k):
    assert 5<=k<=472
    p,shift=(5,60) if k<=10 else (11,66)
    pairs=[(128*b+s,128*b+s+shift) for b in range(8) for s in range(59)]
    ids=[None]*1024
    for x,(i,j) in enumerate(pairs):
        assert i//128==j//128 and j%128>=59
        assert i%p==j%p
        assert ids[i] is None and ids[j] is None
        label=x if x<k else i%p
        ids[i]=ids[j]=label
    for i,v in enumerate(ids):
        if v is None:
            ids[i]=i%p
    return ids


def check_pairs():
    for k in range(5,473):
        labels=groups(k)
        p,shift,width,b=(5,60,52,9) if k<=10 else (11,66,108,65)
        counts=Counter(labels)
        assert set(counts)==set(range(k)) and min(counts.values())>=2
        residue={}
        for i,l in enumerate(labels):
            assert residue.setdefault(l,i%p)==i%p
        for j in range(640):
            s,u=divmod(j,11)
            assert 649<=11*(s+shift)+u<1408
            for band in range(8):
                assert labels[128*band+s]==labels[128*band+s+shift]
        assert min(11*p,width)>=43+b
        if k<=10:
            assert {x//256 for c in range(1536,1536+k-1) for x in range(6*c,6*c+6)}=={36}
            assert 256*3%6==0 and 3+1+5==b
        assert 1536+k<=2560 and k+1<Q
    assert all(6*((r*256+5)//6)+5<256*(r+1) for r in range(60))
    print("Ranks 5 through 472. All 468 partitions keep all 640 matches and no singleton class.")
    for k in (5,10,11,128,461,472):
        labels=groups(k)
        assert {labels[i] for i,u in slots(52 if k<=10 else 108)}<=set(range(k))
        print("Rank, multiplicity range",k,min(Counter(labels).values()),max(Counter(labels).values()))


def check_distinct():
    assert pow(983270775,2,Q)==Q-1
    for s in [983270775,Q-983270775]:
        table=[(i%1024,pow(s,i//1024,Q)) for i in range(4097)]
        assert len(set(table[:-1]))==4096 and table[-1]==table[0]
    observed = {i for i in range(1024)
                 if any(148<=(16768+11*i+j)%256 and 66<=(16768+11*i+j)//256<=108
                        for j in range(11))}
    assert observed=={i for i,u in slots(108)} and len(observed)==461
    for a in range(10):
        v={128*b+s for b in range(8) for s in AUX|{(64*a+j)//11 for j in range(32,64)}}
        for i in ANCHORS:
            assert i not in v and len(v|{i})<=57
    for k in range(461,1025):
        assert {j%k for j in range(1408,2560)}==set(range(k))
    assert 2*sum(128**i for i in range(5))<Q//2
    print("Ranks 461 through 1024. Distinct 4096 powers in both factors. Every exponent occurs on the tail.")
    print("Together the constructions cover",len(set(range(5,473))|set(range(461,1025))),"ranks.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check_pairs()
    check_distinct()
