from hashlib import sha256
from pathlib import Path
from slots import BASE, fixtures, tags, select, free_columns, source, front
from locality import dependent


def pinned(path,digest):
    assert sha256(path.read_bytes()).hexdigest()==digest
    return path.read_text()


def model():
    coins=Path("model/moving/points.hpp")
    text=pinned(coins,"2540b95841e65ff658d65e43a61261bd249dd9d8031b68dc9b51f8da308365bb")
    coins.write_text(text.replace("entries.size()==56","blocks.size()==1024")
                    .replace("a=eq(0,5)[0]","a=eq(0,5)")
                    .replace("mul(weights[k/5],a)","mul(weights[k/5],a[k==45])"))
    fold=Path("model/moving/history.hpp")
    text=pinned(fold,"a210d17d32fb3b7354ca2d428cc121cba5971f94511818535a40fbd4883e0c9c")
    fold.write_text(text.replace("s*tape[2048*k+i]",
                                 "s*(k!=45?tape[2048*k+i]:i?tape[2048*k+i-1]:-tape[2048*k+2047])")
                    .replace("s*c[i]","s*(k!=45?c[i]:i?c[i-1]:-c[2047])"))
    body=pinned(BASE/"zerorows/physical.cpp","4d2f14062786a3d6108fbcea35813c682a1a4b9a7dae0b4fee1c4f813194d632")
    Path("windows.hpp").write_text(body[:body.index("void support(")])


def table(name,labels):
    root=Path(name+".root")
    with root.open("w") as out:
        if name=="circuits":
            for i,s in enumerate(dependent()):
                for c in sorted(s):
                    print(i,c,1,file=out)
        else:
            targets,singletons=tags(labels)
            free=dict(zip(singletons,enumerate(free_columns())))
            for i,c in enumerate(targets):
                print(i,c,1,file=out)
                if i==singletons[0]:
                    print(i,45,1,file=out)
                if i in free:
                    index,col=free[i]
                    print(i,col,1-2*(index%2),file=out)
    assert len(root.read_text().splitlines())==(1622 if name=="circuits" else 1623)
    print(name,"root",sha256(root.read_bytes()).hexdigest())
    with Path(name+".plan").open("w") as out:
        print(*labels,file=out)
        for j in sorted({source(r,b,i)[0] for r in range(0,512,16) for b,i in front(r)}):
            print(j,*(a.row for a in select(labels,j)),file=out)


if __name__=="__main__":
    model()
    for key,group in fixtures().items():
        table(key,group)
    table("circuits",tuple(range(1024)))
