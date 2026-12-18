from collections import Counter
from slots import ROWS, LATE, CUT, touched, front, source, native
from coverage import scope


def circuits():
    return [set(range(385+i,1024,21)) for i in range(21)]


def dependent():
    domains=scope()
    tags=sorted(domains["mask"]+domains["last"])
    free=iter(c for c in domains["untested"] if c>=1408)
    assert len(tags)==385 and min(tags)>=1408
    support=[set() for _ in ROWS]
    for i,c in enumerate(tags):
        support[i].add(c)
    support[0].add(45)
    for block in circuits():
        for x in sorted(block)[:-1]:
            c=next(free)
            support[x].add(c)
            support[max(block)].add(c)
    assert len(set(map(tuple,map(sorted,support))))==1024
    assert all(row for row in support)
    assert len(set.union(*support)-{45})==1003
    return support


def low_indices(r):
    columns={source(r,b,i)[0] for b,_ in front(r) for i in (0,1)}
    return {i for x in range(65,110) for j in columns for i,_ in native(x,j)}


def missing(indices):
    return min(len(block-indices) for block in circuits())


def check():
    groups=circuits()
    assert len(set.union(*groups))==sum(map(len,groups))==639
    assert sorted(map(len,groups))==[30]*12+[31]*9
    table=dependent()
    for block in groups:
        counts=Counter(c for i in block if i!=max(block) for c in table[i])
        assert counts==Counter(table[max(block)])
    print("Distinct input rows, rows in circuits, rank",len(table),639,1003)
    for a,C in enumerate(CUT):
        used=set.union(*(touched(x,C) for x in LATE))
        assert missing(used)>0
        print("Repair, images, minimum omitted in any circuit",a,len(used),missing(used))
    reads=[low_indices(r) for r in range(0,512,16)]
    assert min(map(missing,reads))>0
    print("Low layouts, largest read, minimum omitted",len(reads),max(map(len,reads)),min(map(missing,reads)))
    assert missing(set(range(11,1013)))==0
    first=groups[0]
    assert not missing(first) and missing(first-{min(first)})==1
    print("Full circuit fails the projection test. Dropping any one term restores independence.")


if __name__=="__main__":
    check()
