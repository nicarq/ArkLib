import csv
import hashlib
from pathlib import Path
import argparse
from urllib.request import urlopen

base = Path(__file__).resolve().parent
root = base.parent
pins = root / "aligned" / "fragments" / "sources.tsv"
wanted = {
    "FiniteMethod", "WeightedLocalLemma", "FiniteDoobFreedman",
    "ConditionalMGFStep", "WithoutReplacementCoupling",
}

def hashed_source(entry, cache, fetch):
    repo, rev, path = (entry[k] for k in ("repo", "commit", "path"))
    rel = Path(repo.replace("/", "_")) / path
    file = cache / rel
    if file.is_file():
        data = file.read_bytes()
    elif fetch:
        with urlopen(f"https://raw.githubusercontent.com/{repo}/{rev}/{path}", timeout=45) as response:
            data = response.read()
    else:
        raise FileNotFoundError(f"Missing pinned Lean source {rel}. Supply a source cache or use --fetch.")
    if hashlib.sha256(data).hexdigest() != entry["sha256"]:
        raise ValueError(f"Unexpected SHA-256 for {rel}")
    return data

def stage(out, cache, fetch=False):
    files = {}
    with pins.open() as source:
        for entry in csv.DictReader(source, delimiter="\t"):
            path = Path(entry["path"])
            if path.stem not in wanted:
                continue
            dest = path.relative_to("lean") if path.parts[0] == "lean" else path
            if dest.is_absolute() or ".." in dest.parts or dest in files:
                raise ValueError("Invalid module path")
            files[dest] = hashed_source(entry, cache, fetch)
    if {p.stem for p in files} != wanted or len(files) != len(wanted):
        raise ValueError("Incomplete pin set")
    for path, data in files.items():
        dest = out / path
        dest.parent.mkdir(exist_ok=True, parents=True)
        dest.write_bytes(data)
    retry = root / "aligned" / "fragments" / "Retry.lean"
    (out / retry.name).write_bytes(retry.read_bytes())
    print("Verified five upstream modules by SHA-256 and staged the local retry lemma.")

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("out", type=Path)
    ap.add_argument("cache", type=Path)
    ap.add_argument("--fetch", action="store_true")
    args = ap.parse_args()
    stage(args.out, args.cache, args.fetch)
