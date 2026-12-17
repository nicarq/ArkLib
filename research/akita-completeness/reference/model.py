from pathlib import Path
from hashlib import sha256
import shutil
import json

BASE=Path(__file__).resolve().parents[1]

def schedule():
    data=json.loads((BASE/"witness/input/fp32_dense.aks").read_text())
    route,=[row["schedule"] for row in data["rows"]
            if row["schedule"]["root"]["input_witness_len"]==2**30]
    levels=[route["root"],*route["recursive_folds"]]
    groups=[level["params"]["groups"]["entries"][0] for level in levels]
    inner=groups[0]["profile"]["inner"]["digits"]
    assert (inner["log_basis"],inner["num_digits"])==(7,5)
    folds=[(1<<g["opening"]["log_basis_open"],g["opening"]["num_digits_fold"])
           for g in groups[:4]]
    assert folds==[(8,6),(16,3),(16,3),(32,2)]
    assert [(x["input_witness_len"],x["output_witness_len"]) for x in levels[:4]]==[
        (2**30,57546368),(57546368,3908608),(3908608,755712),(755712,252416)]
    return folds

def correct(path,digest,old,new):
    assert sha256(path.read_bytes()).hexdigest()==digest
    src=path.read_text()
    assert src.count(old)==1
    path.write_text(src.replace(old,new))

def stage():
    folds=schedule()
    out=Path("model")
    out.mkdir()
    paths=[p.relative_to(BASE) for folder in ("moving","aligned","consecutive","law")
           for p in (BASE/folder).glob("*.hpp")]
    paths.extend(map(Path,["aligned/check.cpp","aligned/low.cpp","consecutive/dump.cpp",
                           "aligned/independent.py","aligned/prefix.py","denseb/verify.py",
                           "law/verify.py","selectors/field.py","selectors/point.py"]))
    for p in paths:
        (out/p).parent.mkdir(exist_ok=True)
        shutil.copyfile(BASE/p,out/p)
    b,d=folds[0]
    correct(out/"moving/history.hpp","9c6b3a2229a69195c9a0366609086a26b8bc57b5d11e57575583615f05f946e1",
            "digits(y,0,v,128,6,2048)",f"digits(y,0,v,{b},{d},2048)")
    correct(out/"aligned/prefix.py","7b400ce2fca33ebb29cddd47960149a244c2f308922b4499afebba48e5730d71",
            "        if any(v):cells[divmod(6*k,256)]=v",
            f"        for d,digit in enumerate(parts(planes(v,{b},{d},2048),2048)):\n"
            f"            if any(digit):cells[divmod({d}*k+d,256)]=digit")
    return folds

if __name__=="__main__":
    stage()
