from hashlib import sha256
from pathlib import Path
from allowances import ROOT, TRACE, grid, bands, baseline, columns
from mode_bounds import COST

CASES=("constant","alternating","field","separate","repeat","two","rank56")


def check_source(name):
    cat=(ROOT/"score/examples.log").read_text()
    rank=(ROOT/"characters/rank56.log").read_text()
    repeated={r[0]:r[2] for r in (v.split() for v in (ROOT/"shifts/hashes.tsv").read_text().splitlines()[1:])}
    digest=sha256(Path(name+".source").read_bytes()).hexdigest()
    if name=="rank56":
        assert f"{digest}  {name}.source" in rank
    elif name in repeated:
        assert repeated[name]==digest
    else:
        assert f"{name} source {digest}" in cat

    rows=[tuple(map(int,r.split())) for r in Path(name+".pairs").read_text().splitlines()]
    others=[[tuple(map(int,r.split())) for r in Path(name+suffix).read_text().splitlines()]
            for suffix in (".trace",".harm")]
    assert len(rows)==512
    for r,((j,t,m),trace,harm) in enumerate(zip(rows,*others,strict=True)):
        assert r==j==trace[0]==harm[0] and t==trace[1] and m==harm[3]
        assert t<=TRACE and m>=COST*10**12
    print(name,max(t for _,t,_ in rows),min(m for _,_,m in rows),digest)


def retained(name):
    text=Path(name+".images").read_bytes()
    digest=sha256(text).hexdigest()
    if name=="rank56":
        assert f"{digest}  {name}.images" in (ROOT/"characters/rank56.log").read_text()
    else:
        assert f"{name} images {digest}" in (ROOT/"score/examples.log").read_text()
    energies=list(map(int,text.split()))
    assert len(energies)==2400 and all(0<=x<=14336 for x in energies)
    assert [j for a in range(4) for j in columns(29,a)]==list(range(32))
    difference=sum(grid.tariff(0)[x]-grid.moments(0)[0] for x in energies[2320:2352])
    print("296-image test",name,baseline()+difference)
    assert baseline()+difference<=510*10**9


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    print("case, maximum trace, minimum pair cost times 10^12, source SHA-256")
    for label in CASES:
        check_source(label)
    bands()
    for label in ("separate","repeat","two","rank56"):
        retained(label)
