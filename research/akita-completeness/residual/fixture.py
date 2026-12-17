from hashlib import sha256
from pathlib import Path
import sys
import aligned
import joint
import occupied
import bridge


def stage(case):
    if case=="late":
        data=[]
        cols=range(2560)
        for i in range(1024):
            row=bytearray([1])*2560
            row[i]=2
            data.append(bytes(row))
    elif case=="aligned":
        data=list(aligned.dense())
        cols=range(2560)
        aligned.certify(aligned.patterns(),True)
    elif case=="occupied":
        data=list(occupied.dense())
        cols=range(2560)
        for a in range(10):
            occupied.validate(data,a,occupied.stencil(a))
    elif case=="eleven":
        cols,data=joint.example(case)
        primary,h,aux=bridge.certificate()
        lines=[]
        for n,(i,v) in enumerate((primary|aux).items()):
            a=11*i//512 if i in primary else n-30
            assert i in primary or 11*i>=5120
            terms=" ".join(f"{j} {joint.Q-w}" for j,w in v.items() if j!=i)
            lines.append(f"{a} {i} {len(v)-1} {terms}")
        Path("plan").write_text("\n".join(lines)+"\n")
        Path("pivot").write_text(str(h))
    else:
        cols,data=joint.example(case)
        joint.words(cols,data)
        outside=case=="seven"
        plan,_=joint.search(cols,data,outside_only=outside)
        joint.validate(cols,data,38,plan,outside)
        lines = [f"{a} {i} {len(terms)} " + " ".join(f"{j} {w}" for j,w in terms.items())
                 for a,row in plan.items() for i,terms in row.items()]
        Path("plan").write_text("\n".join(lines)+"\n")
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
