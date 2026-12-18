from hashlib import sha256
from math import isqrt
from pathlib import Path
import subprocess
from cell_moments import ROOT,tail


def up(x):
    return isqrt(x-1)+1 if x else 0


def profile(name):
    lines = subprocess.check_output(["./correlation",name+".source"],text=True).splitlines()
    assert len(lines)==512
    result = []
    for r,line in enumerate(lines):
        index,u,f,v,g,w,h,t,z = map(int,line.split())
        assert r==index and t==u+v+w
        assert w<=tail(r)+tail(r+512)
        for a,b in ((u,f),(v,g),(w,h),(t,z)):
            assert a*a<=b<=64*a*a
        assert up(z)<=up(f)+up(g)+up(h)
        result.append((u,f,z))
    return result


def direct(raw,r):
    cells = [raw[i*128:(i+1)*128] for i in range(r,15808,512)]
    coeff = [sum(x[i]*x[(i+d)%128]*(1 if i+d<128 else -1)
                 for x in cells for i in range(128)) for d in range(128)]
    return coeff[0],sum(c*c for c in coeff)


def cases():
    reference = (ROOT/"shortspan/cases.log").read_text().splitlines()
    for name in ("constant","alternating","field","repeat","two","separate","rank56"):
        data = Path(name+".source").read_bytes()
        assert len(data)==30720*128
        assert any(x.startswith(name+" ") and x.endswith(sha256(data).hexdigest()) for x in reference)
        rows = profile(name)
        traces = [list(map(int,line.split())) for line in Path(name+".trace").read_text().splitlines()]
        assert len(traces)==512
        for r,(_,_,s) in enumerate(rows):
            assert traces[r][0]==r and traces[r][1]<=416*s
        for r in (0,447,448,511):
            assert direct(memoryview(data).cast("b"),r)==rows[r][:2]
        costs = [171*up(f)+1465*max(0,u-135000) for u,f,_ in rows]
        moment = sum(x**8 for x in costs)
        avg = up(up(up((moment+511)//512)))
        assert 512*(avg-1)**8 < moment <= 512*avg**8
        print(name,"max energy",max(u for u,_,_ in rows),"max radius",max(up(f) for _,f,_ in rows),
              "max and eighth norm in millionths",max(costs),avg)


def controls():
    source = bytearray(30720*128)
    for i in (0,1024,15807):
        source[i*128]=1
    source[127]=1
    path=Path("control.source")
    path.write_bytes(source)
    ref=profile("control")
    assert ref[0]==(3,11,11) and ref[447]==(1,1,1)
    for i in (15808,29696):
        source[i*128]=2
    path.write_bytes(source)
    later=profile("control")
    assert all(a[:2]==b[:2] for a,b in zip(ref,later,strict=True)) and later!=ref
    assert later[448][2]==16 and later[0][2]==51
    source[128:256]=bytes([1])*128
    path.write_bytes(source)
    assert profile("control")[1][1]>128**2
    print("Matched boundary, wrap, suffix mutation and concentrated vector controls.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    controls()
    cases()
