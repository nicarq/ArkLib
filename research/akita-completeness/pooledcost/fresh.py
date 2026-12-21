import hashlib
import subprocess
import sys
from pathlib import Path

SRC = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SRC / "moving"))
from root import challenges, instance, stream

CASES = ((6, 910371), (17, 310489), (56, 751871))
DRAWS = 4


def capture(rows, seed):
    name = f"scatter{rows}"
    command = "scatter6" if rows == 6 else "scatter56"
    instance(seed, seed + 83, rows)
    masks = Path("masks").read_bytes()
    points = Path("points").read_bytes()
    original = None
    for r in range(DRAWS):
        trial = seed + 409 * (r + 1)
        Path("masks").write_bytes(masks[:-3840] + challenges(trial)[-3840:])
        Path("points").write_bytes(points[: 85 * 16] + stream(trial)[85 * 16 :])
        subprocess.run(["./profiles", command], check=True, stdout=subprocess.DEVNULL)
        data = Path(f"{command}.bin").read_bytes()
        assert len(data) == 12 * 512 * 128
        images = data[3312 * 128 : 5712 * 128]
        if r:
            assert images == original
        else:
            original = images
        Path(f"{name}-{r}.bin").write_bytes(data)
        print(name, trial, hashlib.sha256(data).hexdigest(), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for case in CASES:
        capture(*case)
