from hashlib import sha256
from pathlib import Path
from itertools import combinations
import sys

BASE=Path(__file__).resolve().parents[1]
Q=2**32-99
CHAIN=((1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),
       (1,1,0,0),(0,1,1,0),(0,0,1,1),(0,0,0,-2))

PAIRS=tuple(combinations(range(8),2))
AVAILABLE=[j for j in range(640) if j%64 not in range(36,44)]


def rotation(b,s):
    left,right=PAIRS[(s-59)%len(PAIRS)]
    i=left if b==right else b-int(b>right)
    return AVAILABLE[7*(s-59)+i]


def label(i,s):
    return 512+59+8*i+s-100 if 100<=s<108 else 128*i+s


def description(case,b,s):
    if s<59:
        return {128*b+s if b<5 else 640:1}
    if case=="rotating":
        return {rotation(b,s):1}
    if case=="single":
        return {59:1+(b==(s-59)%8)}
    assert case in ("chain","shifted")
    return {label(i,s):v for i,v in enumerate(CHAIN[b]) if v}


def rows(case):
    for i in range(1024):
        parts=description(case,*divmod(i,128))
        base=sum(parts.values())
        row=[base]*2560
        for j,v in parts.items():
            row[j]+=v
        if case=="shifted" and i%128>=59:
            row[640]+=1 if i//128<7 else -1
        yield row


def verify(case):
    assert 4*sum(128**d for d in range(5))<Q//2
    labels={label(i,s) for i in range(4) for s in range(59,128)}
    assert len(labels)==276 and max(labels)<640
    strips={64*a+k for a in range(10) for k in range(36,44)}
    assert not strips & labels
    bands=set()
    for b in range(8):
        band=tuple(tuple(description(case,b,s).items()) for s in range(128))
        bands.add(band)
    assert len(bands)==8
    for i,row in enumerate(rows(case)):
        assert set(row)<={-4,-3,-2,-1,1,2,3,4}
        assert len(set(row[649:]))==1
        if i>=709:
            assert all(row[k]==row[1408] for k in strips)
    if case=="single":
        matrix=[[description(case,b,s)[59] for b in range(8)] for s in range(59,67)]
        assert matrix==[[1+(a==b) for b in range(8)] for a in range(8)]
        assert 9%Q


def stage(case):
    verify(case)
    src=(BASE/"residual/history.cpp").read_bytes()
    assert sha256(src).hexdigest()=="6068b1394e5f777d49e7e692bab1bb31ae3a4f606e3dfc26e7cf7a5e12c15878"
    ref=src.decode()
    Path("tools.hpp").write_text(ref[:ref.index("bool group(")]+ref[ref.index("int pivotCount("):ref.index("void late(")])
    data=rows(case)
    cols=range(2560)
    count=0
    with Path("root").open("w") as f:
        for i,row in enumerate(data):
            entries=[f"{i} {k} {v}\n" for k,v in zip(cols,row,strict=True) if v]
            count+=len(entries)
            f.writelines(entries)
    code = Path("model/moving/points.hpp")
    assert sha256(code.read_bytes()).hexdigest() == "2540b95841e65ff658d65e43a61261bd249dd9d8031b68dc9b51f8da308365bb"
    src = code.read_text()
    for old, new in (("abs(a.s)==1", "(a.s!=0&&-64<=a.s&&a.s<=63)"),
                     ("entries.size()==56", f"entries.size()=={count}")):
        assert src.count(old) == 1
        src = src.replace(old, new)
    code.write_text(src)
    print(case, count, "nonzero entries")
    for name in ("root", "masks"):
        print(name, sha256(Path(name).read_bytes()).hexdigest())


if __name__ == "__main__":
    stage(sys.argv[1])
