import json
from pathlib import Path
import subprocess
from contextlib import redirect_stdout
import sys

BASE=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(BASE/"reach"))
from checks import distance, loss, plane, other, raw
from prices import fixed_part
from regenerate import all_records, instance, digest, keys
from run import tables, old

def verify(index,src):
    profile=[fixed_part(j,col) for j,col in enumerate(src["columns"])]
    Path("price-profile.json").write_text(json.dumps(profile))
    h,v=raw(src)
    d=distance(h)
    charge=int(subprocess.check_output([sys.executable,"-B",str(Path(__file__).with_name("cut.py"))]))
    assert d>=1600000 and charge>=20
    print(index,h,v,d,charge,int((1-loss(v,d)-plane-other)*10**6),
          digest("score.json"),sep="\t",flush=True)

def recheck():
    print("case\ttrace\tsecond_moment\tdistance\tabove_019_bits\tsuccess_ppm\tsha256")
    prior=list(all_records())
    for i,(key,record) in enumerate(zip([*keys(),int(prior[5]["seed"],16)],prior,strict=True)):
        instance(key)
        Path("root").write_bytes((BASE/"moving/controls/aligned.root").read_bytes())
        assert all(digest(f)==record[f] for f in ("root","masks","points","fixture"))
        with open(f"case{i}.log","wb") as out:
            subprocess.run(["./check"],check=True,stdout=out,stderr=subprocess.STDOUT)
        assert "joint 164\n" in Path(f"case{i}.log").read_text()
        tables(old.read(Path("."),"fixed"))
        verify(i,json.loads(Path("score.json").read_text()))
    import probe
    probe.aligned=Path.cwd()/"model/aligned"
    with Path("signed.json").open("w") as out, redirect_stdout(out):
        probe.run()
    signed=json.loads(Path("signed.json").read_text())
    assert signed["code"]==0 and signed["fresh"]==164 and signed["tables"]
    verify("signed",json.loads(Path("score.json").read_text()))

if __name__=="__main__":
    recheck()
