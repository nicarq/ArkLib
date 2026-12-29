import re
import struct
from pathlib import Path

sums = {}
for line in Path("cross/stderr").read_text().splitlines():
    if line.startswith("slot "):
        s = line.split(" [")[0]
    if not line.startswith("rawfield "):
        continue
    m = re.search(
        r"SumcheckRound \{ protocol: (\w+), level: (\d+), stage: (\d+), round: (\d+) \}",
        s,
    )
    if not m:
        continue
    proto, level, stage, roundno = m.groups()
    if proto not in ["Stage2", "ExtensionOpeningReduction"]:
        continue
    raw = bytes.fromhex(line.split("[", 1)[1].split("]")[0].replace(",", " "))
    accepted = [a[0] for a in struct.iter_unpack("<I", raw) if a[0] < 4294967197][:4]
    k = proto, int(level)
    assert stage == "0" and len(sums.get(k, [])) == int(roundno)
    sums.setdefault(k, []).append(tuple(accepted))
for h, live in enumerate([57546368, 3908608, 755712, 252416, 114688, 81152], 1):
    p = list(
        struct.iter_unpack("<4Q", Path(f"runs/random/point{live}.u64").read_bytes())
    )
    key = ("Stage2", 0) if h == 1 else ("ExtensionOpeningReduction", h)
    ep = sums[key]
    z = (0,) * 4
    print("level", h, key, len(p), len(ep))
    assert (ep if h == 1 else ep[:5] + [z, z] + ep[5:]) == p
    if h >= 2:
        assert p[5 : 5 + 7] != ep[5 : 5 + 7]
        assert ep != sums["Stage2", h - 1][: len(ep)]
