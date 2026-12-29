import os
import subprocess
from pathlib import Path

assert Path.cwd().samefile(Path(__file__).resolve().parent)


def launch(tag, kind, seed=1, tape=None, index=None, replacement=1):
    folder = Path("runs") / tag
    if folder.exists():
        msg = (folder / "stdout").read_text()
        assert "verified=true" in msg or "simulation_complete=true" in msg, (
            tag,
            "incomplete",
        )
        return
    env = {
        k: v
        for k, v in os.environ.items()
        if not k.startswith(("PAIR_", "FPRIME_", "PGL_", "AKITA_"))
    }
    if index is not None:
        env.update(PAIR_INDEX=str(index), PAIR_REPLACEMENT=str(replacement))
    if tape is not None:
        env.update(PAIR_TAPE=str(tape))
    print("start", tag, flush=True)
    subprocess.run(["bash", "launch.sh", tag, kind, str(seed)], env=env, check=True)
    print("done", tag, (folder / "stdout").read_text().strip(), flush=True)
    rss = int(
        next(
            s
            for s in (folder / "stderr").read_text().splitlines()
            if "maximum resident set size" in s
        ).split()[0]
    )
    assert rss < 10_000_000_000
    assert (
        len(
            [
                s
                for s in (folder / "stderr").read_text().splitlines()
                if s.startswith("kept ")
            ]
        )
        == 7
    )
    if tag == "random-native":
        for name in ("proof", "commitment"):
            assert (folder / name).read_bytes() == (
                Path("runs/stock") / name
            ).read_bytes()


K = ("random", "zero", "dig64")
if __name__ == "__main__":
    launch("random-native", "random")
    launch("random-1", "random", tape=1)
    launch("random-1-0", "random", tape=1, index=0)
    for k in K:
        launch(f"{k}-native", k)
        launch(f"{k}-native-0", k, index=0)
        launch(f"{k}-1", k, tape=1)
        for i in [0, 5242879, 219783, 1729007]:
            launch(f"{k}-1-{i}", k, tape=1, index=i)
    launch("random-1-repeat", "random", tape=1)
