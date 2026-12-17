from pathlib import Path
from hashlib import sha256
import gzip
import json
import subprocess
import sys

base = Path(__file__).resolve().parent
aligned = base.parent / "aligned"
sys.path.insert(0, str(aligned))
from run import instance, keys, digest

def records():
    for name in ["first", "last"]:
        for line in (aligned / (name + ".jsonl")).read_text().splitlines():
            yield json.loads(line)

def all_records():
    yield from records()
    yield json.loads((base/"holdout.json").read_text())

def score(i, record):
    path = base / "scores" / f"{i}.json.gz"
    blob = gzip.decompress(path.read_bytes())
    assert sha256(blob).hexdigest() == record["score.json"]
    return json.loads(blob)

if __name__ == "__main__":
    out = Path(sys.argv[1])
    out.mkdir(exist_ok=True)
    for i, (key, record) in enumerate(zip(keys(), records(), strict=True)):
        instance(key)
        Path("root").write_bytes((base.parent / "moving/controls/aligned.root").read_bytes())
        assert i == record["index"] and record["tables"] and record["code"] == 0
        for p in ["root", "masks", "fixture", "points"]:
            assert digest(p) == record[p]
        subprocess.run(["./check"], stdout=subprocess.DEVNULL, check=True)
        assert digest("score.json") == record["score.json"]
        raw = Path("score.json").read_bytes()
        (out / f"{i}.json.gz").write_bytes(gzip.compress(raw, mtime=0))
        print(i, digest("score.json"), flush=True)
