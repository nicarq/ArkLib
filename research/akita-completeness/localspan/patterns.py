from pathlib import Path
from limits import Q


def pivots(rows):
    basis={}
    for i,row in enumerate(rows):
        work = row
        for j in range(len(row)):
            if work[j]==0:
                continue
            if j not in basis:
                scale=pow(work[j],-1,Q)
                basis[j]=[scale*x%Q for x in work]
                yield i
                break
            work=[(x-work[j]*y)%Q for x,y in zip(work,basis[j],strict=True)]


def check(line,k,expected):
    *patterns,code=line.split()
    assert len(code)==64 and len(patterns)==4
    assert all(len(a)==8 for a in patterns)
    table=[int(code[8*(i//16)+i%8]) for i in range(128)]
    labels=[int(c) for t in table for c in patterns[t]]
    assert set(labels)==set(range(k))
    for j in range(640):
        s=j//11
        assert j+64*11<1408
        for b in range(8):
            assert labels[128*b+s]==labels[128*b+s+64]
    assert all(6*c%256==0 for c in range(0,2560,128))
    assert {c%5 for c in range(1408,2560) if c%128}==set(range(5))
    w=[[int(j%30==u) for j in range(256)] for u in range(30)]
    w.extend([int(j==u) for j in range(256)] for u in range(6))
    for r in range(5):
        groups={}
        for j in range(256):
            m=256*r+j
            i,u=divmod(m,11)
            read=tuple((labels[(8*m+t)//11],(8*m+t)%11) for t in range(8))
            assert read==tuple((int(patterns[table[i]][(8*u+t)//11]),(8*u+t)%11)
                               for t in range(8))
            key=(table[i],u)
            groups.setdefault(key,[0]*256)[j]=1
        w.extend(groups.values())
    s=[]
    for r in range(66,109):
        row=[]
        for j in range(256):
            i,u=divmod(256*r+j-16768,11)
            row.append((11*labels[i]+u+1)**2)
        s.append(row)
    basis=list(pivots(w+s))
    assert basis[-43:]==list(range(len(w),len(w)+43))
    unused=list(pivots([row[224:] for row in s]))
    assert len(unused)==32 and len(basis)==expected+43
    print("Labels, initial space, total, unused",k,expected,len(basis),len(unused))
    print("Unused pivot rows",*[66+j for j in unused])


def collapsed():
    for p in (1,2,4):
        rows=[]
        for r in range(66,109):
            rows.append(tuple(divmod((256*r+j-16768)%(11*p),11) for j in range(256)))
        assert len(set(rows))==11
        assert all(x==y for x,y in zip(rows[:-11],rows[11:],strict=True))
    print("Constant and alternating signed rank one, and period four. At most eleven distinct rows.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    lines=Path(__file__).with_suffix(".txt").read_text().splitlines()
    for k,(line,d) in enumerate(zip(lines,(203,209,200),strict=True),2):
        check(line,k,d)
    print("The two-label certificate also applies to the signed rank-one family.")
    collapsed()
