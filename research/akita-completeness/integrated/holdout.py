from hashlib import sha256
from pathlib import Path
import gzip
import json
import subprocess

from envelope import fits, groups, root
from regenerate import digest, instance
from prices import tail_table
from energy import analyze
from run import coords, old, stream, tables, tensor, zero

def holdout():
    raw = (root/"limits.json").read_bytes()
    limits = json.loads(raw)
    assert sha256(raw).hexdigest() == "89c8703d79065fe48833f608d2be60d09ae0289190405f79e8c43f2d3aa5686c"
    seed = sha256(b"akita aligned holdout v1\n" + raw).hexdigest()
    key = int(seed,16)
    instance(key)
    Path("root").write_bytes((root.parent/"moving/controls/aligned.root").read_bytes())
    outcome = {f:digest(f) for f in ["root","fixture","points","masks"]}
    outcome.update(seed=seed,index=5)
    _,_,x,eta,rho = coords(stream(key))
    outcome["tensor"] = tensor(x[2:],eta,rho)
    assert outcome["tensor"] != zero
    with open("solver.log","wb") as stream_out:
        status = subprocess.run(["./check"],stdout=stream_out,stderr=subprocess.STDOUT)
    outcome["code"] = status.returncode
    if status.returncode:
        return outcome
    tables(old.read(Path("."),"fixed"))
    outcome["tables"] = True
    for f in ("witness5","witness6","score.json"):
        outcome[f] = digest(f)
    blob = Path("score.json").read_bytes()
    src = json.loads(blob)
    Path("5.json.gz").write_bytes(gzip.compress(blob,mtime=0))
    outcome["fits"] = fits(src,limits)
    outcome["violations"] = [sum(x>y for x,y in zip(row,cap,strict=True))
                             for row,cap in zip(groups(src),limits,strict=True)]
    outcome.update(analyze(src,tail_table(Path("tails"))))
    return outcome

if __name__ == "__main__":
    print(json.dumps(holdout(),sort_keys=True))
