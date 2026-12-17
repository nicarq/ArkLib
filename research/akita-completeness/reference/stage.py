from pathlib import Path
from hashlib import sha256
import sys
import runpy
from model import stage

HERE = Path(__file__).resolve().parent
PIVOTS = HERE.parent / "pivots"
sys.path.insert(0, str(PIVOTS))

def inputs():
    folds = stage()
    print("Schedule fixed. Response radices and depths",folds)
    sources = runpy.run_path(str(PIVOTS/'verify.py'))['sources']
    from windows import tests, possible_reads
    sys.path.insert(0,str(HERE.parent/"moving"))
    from root import placement
    sources()
    code = (PIVOTS/"exercise.cpp").read_text()
    part = code[:code.index("const P& entry(")]
    assert part.count("void assemble(")==1
    assert "digits(response,0,z,8,6,n)" in part
    assert "digits(y,0,v,8,6,2048)" in Path("model/moving/history.hpp").read_text()
    assert "digits(response,0,z,8,6,2048)" in (HERE/"profiles.cpp").read_text()
    Path("assembly.hpp").write_text(part)
    with Path("windows").open("w") as f:
        for w in tests(True):
            print(w.output,w.source,*w.slots,file=f)
    before, used = possible_reads()
    Path("before").write_text(" ".join(map(str,sorted(before))))
    Path("after").write_text(" ".join(map(str,sorted(used))))
    for n in (6,56):
        Path(f"scatter{n}.root").write_text("".join(f"{b} {k} {v}\n" for b,k,v in placement(37,n)))
    for name in ["fixture","masks","points","root","assembly.hpp","windows","before","after",
                 "scatter6.root","scatter56.root"]:
        print(name,sha256(Path(name).read_bytes()).hexdigest())

if __name__ == "__main__":
    inputs()
