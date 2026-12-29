import json
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory

assert __debug__
HERE = Path(__file__).resolve().parent
STAGES = (
    ("ngradebetter", "nb29", (1, 2, 3, 4, 6, 10)),
    ("ngradebetter", "nb23", (2, 4, 6, 8, 12, 16)),
    ("nactual", "na29", (1, 2, 3, 4, 6, 9)),
    ("nactual", "na23", (2, 4, 6, 9, 12)),
)
BINS = (0, 12, 26, 35, 45, 55, 70, 80, 90, 100, 110, 120, 140)


def check(folder, job):
    script, *args = job
    subprocess.run(
        [sys.executable, "-B", HERE / (script + ".py"), *map(str, args)],
        cwd=folder,
        check=True,
    )
    print("ok", script, *args, flush=True)


def main():
    with TemporaryDirectory() as folder, ThreadPoolExecutor(max_workers=4) as pool:

        def group(work):
            for result in pool.map(lambda job: check(folder, job), work):
                assert result is None

        group(
            (name, r, tag[-2:], f"{tag}-{r}.json")
            for name, tag, rs in STAGES
            for r in rs
        )
        group([("ngradetail", "full", b) for b in BINS] + [("nphasebound",)])
        group(("ngradecut", b) for b in BINS)
        for b in BINS:
            path = f"ngradecut-{b}.json"
            want = json.loads((HERE / path).read_text())
            if json.loads((Path(folder) / path).read_text()) != want:
                raise ValueError(path)


if __name__ == "__main__":
    main()
