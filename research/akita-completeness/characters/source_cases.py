from prefix_cost import CENTER, SECOND, FOURTH, LINEAR, MATCHING, REMAINDER, RATE, ratio, width
from cubic import ceildiv, up_sqrt, rawRoot, harmonic, digest, opening_inputs, read
from prices_full import ROOT, t
from flexible import records
from pathlib import Path
from math import ceil


def inputs(name):
    if name in ("constant","alternating","field"):
        source=records(ROOT/"shifts/hashes.tsv")[name]
        metadata=records(ROOT/"harmonics/results.tsv")[name]
        assert digest(name+".source")==source["source"]
        assert digest(name+".basis")==source["opening_basis"]
        for ext,key in ((".trace","trace_sha256"),(".harm","harmonic_sha256")):
            assert digest(name+ext)==metadata[key]
    elif name=="rank56":
        inventory=Path(__file__).with_name("rank56.log").read_text().splitlines()
        for ext in ("source","basis","bounds","trace","harm","images"):
            assert f"{digest(name+'.'+ext)}  {name}.{ext}" in inventory
    else:
        inventory=(ROOT/"score/examples.log").read_text().splitlines()
        for ext in ("source","basis","bounds","trace","harm"):
            assert f"{name} {ext} {digest(name+'.'+ext)}" in inventory
    data=Path(name+".source").read_bytes()
    assert len(data)==30*1024*128 and max(map(abs,memoryview(data).cast("b")))<=16
    basis=Path(name+".basis").read_text().splitlines()
    assert len(basis)==30 and all(row.split()[0]=="P"*128 for row in basis)
    opening=opening_inputs(name,data,{"opening_basis":digest(name+".basis")})
    assert opening==[(4816,157353)]*240
    raw,trace,harm=[read(name+ext) for ext in (".bounds",".trace",".harm")]
    for table in (raw,trace,harm):
        assert [row[0] for row in table]==list(range(512))
    return opening,raw,trace,harm


def inspect(name):
    opening,raw,trace,harm=inputs(name)
    checks=[]
    ratios=[]
    for j in range(512):
        l,h=(171*(j-d)%512 for d in (1,2))
        c,n=opening[j] if j<240 else (0,0)
        center=ceildiv(3*raw[h][1]+37531648,126976)
        assert raw[h][2]==ceildiv(trace[h][1],8)
        variance=ceildiv(9*raw[h][2],126976**2)
        mh=rawRoot(trace[h],variance)
        _,linear,matching,minimum,rest=harm[l][:5]
        assert minimum>=0
        checks.append((center,up_sqrt(variance),mh,linear,matching,rest))
        a,b=harmonic(harm[l])
        w=width(a,b,up_sqrt(variance),mh,n)
        for i in ([t.band(j),4] if j<32 else [t.band(j)]):
            ratios.append(ratio(i,w,c,center,rest))
    worst=list(map(max,zip(*checks,strict=True)))
    assert all(x<=y for x,y in zip(worst,(CENTER,SECOND,FOURTH,LINEAR,MATCHING,REMAINDER),strict=True))
    assert max(ratios)<=RATE
    print(name,*worst,ceil(max(ratios)*10**6),digest(name+".bounds"))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    print("case, high center, standard deviation bound, fourth root, linear, matching, rest, ratio in millionths, raw table")
    for label in ("separate","two","repeat","constant","alternating","field","rank56"):
        inspect(label)
