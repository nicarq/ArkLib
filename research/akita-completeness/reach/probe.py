from pathlib import Path
from hashlib import sha256
import gzip
import json
import subprocess
import sys

here=Path(__file__).resolve().parent
aligned=here.parent/"aligned"
sys.path.insert(0,str(here.parent/"integrated"))
from regenerate import digest, instance, records
from run import old, tables
from energy import tail_table, analyze

def compile_test(source,name):
    subprocess.run(["c++","-std=c++17","-O3","-Wall","-Wextra","-Werror","-I",str(aligned),
                    str(source),"-o",name],check=True)

def run():
    assert digest(here/"Average.lean")=="3f1663701521390f9c9f84ced80eb460a81c4f2d525da35565d2c94bb364a0ac"
    original=(aligned/"check.cpp").read_text()
    guard="k<9+(b<802)&&s==1"
    assert original.count(guard)==1
    Path("signed.cpp").write_text(original.replace(guard,"k<9+(b<802)&&s==((b+k)%2?-1:1)"))
    compile_test("signed.cpp","signed")
    instance(0)
    paired=next(records())
    for f in ("fixture","points","masks"):
        assert digest(f)==paired[f]
    src=here.parent/"moving/controls/aligned.root"
    assert digest(src)==paired["root"]
    rows=[list(map(int,line.split())) for line in src.read_text().splitlines()]
    signed=[(b,k,(-1)**(b+k)) for b,k,s in rows]
    assert len(signed)==56 and sum(s for _,_,s in signed)==0
    Path("root").write_text("".join(f"{b} {k} {s}\n" for b,k,s in signed))
    with Path("signed.log").open("wb") as out:
        result=subprocess.run(["./signed"],stdout=out,stderr=subprocess.STDOUT)
    answer={x:digest(x) for x in ("root","masks","points","fixture")}
    answer["code"]=result.returncode
    if result.returncode==0:
        tables(old.read(Path("."),"fixed"))
        answer["tables"]=True
        blob=Path("score.json").read_bytes()
        answer["score_sha256"]=sha256(blob).hexdigest()
        Path("signed.json.gz").write_bytes(gzip.compress(blob,mtime=0))
        answer.update(analyze(json.loads(blob),tail_table(Path("tails"))))
    print(json.dumps(answer,sort_keys=True))

if __name__=="__main__":
    run()
