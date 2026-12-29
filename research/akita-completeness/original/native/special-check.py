import re
import struct
from pathlib import Path


def convert():
    root = Path("runs/sparse")
    lines = (root / "stderr").read_text().splitlines()
    for s in lines:
        if not s.startswith("selected "):
            continue
        h, n = s.split()[1:]
        key = f"L{h}_n{n}"
        rows = (root / (key + "_chal.txt")).read_text().splitlines()
        with (root / f"L{h}_n0_mask").open("wb") as f:
            for row in rows:
                v = [int(x) for x in re.split("[,:]", row)]
                f.write(
                    struct.pack("<i", len(v) // 2) + struct.pack("<" + "i" * len(v), *v)
                )
        (root / f"L{h}_accepted_z.i32").write_bytes(
            (root / (key + "_z.i32")).read_bytes()
        )


convert()
