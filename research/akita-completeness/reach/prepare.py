from pathlib import Path
import argparse
import csv
import re
import sys

here = Path(__file__).resolve().parent
prior = here.parent / "integrated"
sys.path.insert(0,str(prior))
from stage import hashed_source

def prepare(out,cache,fetch):
    sources = {}
    with (here/"sources.tsv").open() as src:
        for row in csv.DictReader(src,delimiter="\t"):
            path = Path(row["path"])
            dest = path.relative_to("lean") if path.parts[0] == "lean" else path
            if dest.is_absolute() or ".." in dest.parts or dest in sources:
                raise ValueError("Invalid source pin")
            sources[dest] = hashed_source(row,cache,fetch)
    if len(sources) != 8:
        raise ValueError("Incomplete source list")
    print("Verified eight pinned modules by SHA-256.")
    for path in [*prior.glob("*.lean"), *here.glob("*.lean"), here.parent/"aligned/Aligned.lean",
                 here.parent/"aligned/fragments/Retry.lean", here.parent/"fullrank/Envelope.lean"]:
        if Path(path.name) in sources:
            raise ValueError("Module name collision")
        sources[Path(path.name)] = path.read_bytes()
    for rel,data in sources.items():
        dest = out / rel
        dest.parent.mkdir(exist_ok=True,parents=True)
        dest.write_bytes(data)
    declarations = []
    for src in here.glob("*.lean"):
        declarations.extend("AkitaReach."+name for name in re.findall(
            r"^(?:theorem|lemma) ([\w.]+)",src.read_text(),re.M))
    if len(declarations) != len(set(declarations)) or "AkitaReach.twoLevels" not in declarations:
        raise ValueError("Unexpected theorem list")
    (out/"Sweep.lean").write_text("import Reach\n" + "".join(
        f"#print axioms {n}\n" for n in sorted(declarations)))

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("out",type=Path)
    parser.add_argument("cache",type=Path)
    parser.add_argument("--fetch",action="store_true")
    args=parser.parse_args()
    prepare(args.out,args.cache,args.fetch)
