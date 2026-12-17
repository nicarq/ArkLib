from collections import Counter
from functools import cache

N = 2048
Q = 2**32-99
RANK_ONE = (11,58,104,151,197,244,337,663)

@cache
def pieces(r):
    cells = range(max(16768,256*r),min(28032,256*(r+1)))
    return Counter((i-16768)//11 for i in cells)

def active_rows(root,fixed):
    live,regular = set(fixed),set(fixed)
    for r in range(65,109):
        lengths = [n for i,n in pieces(r).items() if i in root]
        if lengths:
            live.add(r)
            if max(lengths)>=2 or r%8==4:
                regular.add(r)
    return live,regular

def counts(rows):
    return [sum(r%8==a for r in rows) for a in range(8)]

def low_cells(rows):
    return 128*sum(c>=2 for c in counts(rows))

def slices(b):
    out = []
    for r in range(109):
        for h in range(2):
            offset = 15808+128*r+64*h
            if offset//1024==b:
                assert (offset+63)//1024==b
                out.append((r,h,offset))
    return out

def opening_charges(live):
    out = {}
    for b in range(15,30):
        if any(r in live for r,_,_ in slices(b)):
            out[b] = 4816
        elif 16<=b<=28:
            out[b] = 0
    return out

def geometry():
    assert all(Q%i for i in range(2,65537))
    assert pow(Q,1024,4096)==1 and pow(Q,512,4096)!=1
    assert [r for r in range(65,109) if 1 in pieces(r).values()]==[67,74,78,85,89,96,100,107]
    assert pieces(100)[802]==1 and (16768+11*802+10)==256*100
    assert [len(slices(b)) for b in range(15,30)]==[9]+[16]*13+[1]
    for r in range(109):
        start = 15808+128*r
        assert start%16==0 and ((start//1024!=(start+127)//1024)==(r%8==4))
        if r%8==4:
            assert start%1024==960
        for h in range(2):
            sites = set()
            for j in range(64*h,64*h+64):
                for k in range(128):
                    i = 128*j+k
                    sites.add((256*(i//2048)+i%256,(i//256)%8))
            assert sites=={(i,k) for i in range(1024*h,1024*(h+1)) for k in range(8)}
    support = {}
    for r in range(65,109):
        support[r] = {i for i,n in pieces(r).items() if n>=2 or r%8==4}
    misses = []
    for a in range(8):
        rows = [r for r in support if r%8==a]
        misses.append(min(len(set().union(*(support[r] for r in rows if r!=skip)))
                          for skip in rows))
    assert min(misses)==96
    sufficient = 1024-min(misses)+1
    assert sufficient==929
    example = set(range(1024))-set().union(*(support[r] for r in (72,80,88,96)))
    assert len(example)==928 and counts(active_rows(example,set())[1])[0]==1
    live,certified = active_rows(set(RANK_ONE),set())
    assert live==certified and counts(certified)==[2]*8 and low_cells(certified)==1024
    assert all(low_cells(active_rows(set(RANK_ONE)-{i},set())[1])<1024 for i in RANK_ONE)
    assert low_cells(active_rows(set(range(8)),set())[1])<1024
    return misses,sorted(certified)

if __name__=="__main__":
    deficits,rows = geometry()
    print("Required missing blocks for each deficient class",*deficits)
    print("Rank-one example with blocks",*RANK_ONE)
    print("Rows guaranteed by these blocks",*rows)
    print("Two qualifying rows per class from 929 or more nonzero root blocks")
    print("Whole T1 blocks",*range(16,29))
    print("First half of row 100 begins at",15808+128*100)
