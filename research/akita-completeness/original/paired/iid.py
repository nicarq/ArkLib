import array
import hashlib
import json
import os
import secrets
import subprocess
import sys
from pathlib import Path

N = 5_242_880
Q = 4_294_967_197


def sha(data):
    return hashlib.sha256(data).hexdigest()


def setup():
    vals = array.array("I")
    assert vals.itemsize == 4 and sys.byteorder == "little"
    vals.frombytes(os.urandom(4 * N))
    rejected = 0
    for i, x in enumerate(vals):
        if x >= Q:
            vals[i] = secrets.randbelow(Q)
            rejected += 1
    return vals.tobytes(), rejected


def prepare(num):
    sample = Path("samples") / f"{num:02d}"
    seeds = sample / "seeds"
    raw = sample / "base.u32"
    record = sample / "parameters.json"
    if not record.exists():
        sample.mkdir(parents=True)
        data, rejected = setup()
        raw.write_bytes(data)
        index = secrets.randbelow(N)
        word = secrets.randbelow(Q)
        j = 4 * index
        m = {
            "sample": num,
            "tape": "1" if num < 12 else "fresh",
            "index": index,
            "old": int.from_bytes(data[j : j + 4], "little"),
            "new": word,
            "rejected": rejected,
            "sha256": sha(data),
        }
        if num >= 12:
            seeds.write_bytes(os.urandom(517 * 32))
            m["seeds_sha256"] = sha(seeds.read_bytes())
        record.write_text(json.dumps(m, sort_keys=True) + "\n")
    return sample, json.loads(record.read_text())


def run(num):
    sample, m = prepare(num)
    tag = f"iid{num:02d}-{m['tape']}"
    source = (sample / "base.u32").read_bytes()
    assert len(source) == 4 * N and sha(source) == m["sha256"]
    j = 4 * m["index"]
    assert int.from_bytes(source[j : j + 4], "little") == m["old"]
    for swapped in [False, True]:
        name = tag if not swapped else f"{tag}-{m['index']}"
        path = sample / "base.u32"
        data = source
        if swapped:
            path = sample / "replacement.u32"
            data = source[:j] + m["new"].to_bytes(4, "little") + source[j + 4 :]
            path.write_bytes(data)
        env = {
            k: v
            for k, v in os.environ.items()
            if not k.startswith(("PAIR_", "FPRIME_", "PGL_", "AKITA_"))
        }
        env.update(PAIR_UNIFORM_FILE=str(path.resolve()), PAIR_TAPE=m["tape"])
        if m["tape"] == "fresh":
            seeds = sample / "seeds"
            assert sha(seeds.read_bytes()) == m["seeds_sha256"]
            env.update(PAIR_DOMAINS=str(seeds.resolve()))
        out = Path("runs") / name
        if not out.exists():
            print("start", name, flush=True)
            subprocess.run(
                ["bash", "launch.sh", name, "random", "1"], env=env, check=True
            )
        assert (out / "setup.u32").read_bytes() == data
        assert "simulation_complete=true" in (out / "stdout").read_text()
        log = (out / "stderr").read_text().splitlines()
        rss = int(next(s for s in log if "maximum resident set size" in s).split()[0])
        assert (
            rss < 10_000_000_000 and len([s for s in log if s.startswith("kept ")]) == 7
        )
        if swapped:
            path.unlink()
        print("done", name, flush=True)
    import csv

    import audit

    with (sample / "deltas.csv").open("w") as f:
        result = audit.compare(tag, name, csv.writer(f))
        print("pair", result, flush=True)


if __name__ == "__main__":
    for ix in list(map(int, sys.argv[1:])) or range(24):
        run(ix)
