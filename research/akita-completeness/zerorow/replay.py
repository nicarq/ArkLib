import json
import sys
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from shutil import copyfile
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("assertions required")
src = Path(sys.argv[1]).resolve()
sys.path.insert(0, str(src / "reference"))
import model

sys.path.insert(0, str(src / "independent"))
import audit

assert model.schedule() == [(8, 6), (16, 3), (16, 3), (32, 2)]
(schedule,) = [
    x["schedule"]
    for x in json.loads((src / "witness/input/fp32_dense.aks").read_text())["rows"]
    if x["schedule"]["root"]["input_witness_len"] == 2**30
]
(line,) = [
    line
    for line in (src / "refs/schedule-catalog.tsv").read_text().splitlines()
    if line.startswith("fp32_dense\tfinal=30:1;precommitted=\t") and "\t73231\t" in line
]
levels = [schedule["root"], *schedule["recursive_folds"]]
for level in levels[:4]:
    (group,) = level["params"]["groups"]["entries"]
    assert "Linf" in group["profile"]["inner"]["matrix"]["security_route"]
print(
    "single final polynomial, no precommitted groups, 73231 bytes, four unfiltered coefficient levels"
)
input_data = audit.read("reachability/coins.json")
original = audit.P
with TemporaryDirectory() as folder:
    audit.P = Path(folder)
    for name in ["model.rs", "sources/akita-types/src/field_reduction.rs"]:
        (audit.P / name).parent.mkdir(parents=True, exist_ok=True)
        copyfile(original / name, audit.P / name)
    for root, setup in [([], input_data["setup"]), ([[0, 1, 1]], {})]:
        out, known, payload, _ = audit.replay(
            {"root": root, "setup": setup, "signs": [{} for _ in range(4)]}
        )
        assert len(payload) == 755712
        print("root entries", len(root))
        print(*out.splitlines()[:4], sep="\n")
        if not root:
            assert not any(known) and not any(payload)
        else:
            used = {k // 128 for k, v in enumerate(payload) if v}
            assert used and all(1248 <= v < 1392 for v in used)
            print("nonzero S3 cells", len(used), min(used), max(used))

C, P, bands = json.loads(Path(sys.argv[2]).read_text())
multiplicities = Counter(j % 512 for j in range(3312, 5712))
assert all(multiplicities[j] == [5, 4, 5, 5][i] for j, i in enumerate(bands))
assert all(row == sorted(row) for row in P) and C == sorted(C) and C[0] == 0
V = sum(multiplicities[j] * P[i][0] for j, i in enumerate(bands))
assert V == 7726610880
assert C[670] == 9039316 and C[671] == 9195897
assert 512 * C[670] < F(3, 5) * V and 512 * C[671] > (F(3, 5) + F(37, 25000)) * V
assert F(C[670], 10**9) ** 4096 < F(1, 2**27810)
print(
    "pooled allowance floor",
    V,
    "prices at 33500, 33550",
    C[670],
    C[671],
    "exhaustion below 2^-27810",
)
assert 12 * 31 * 661 < 496**2 <= 12 * 31 * 662
assert (128 // 4 + 2 * 96) * 8**2 == 14336
assert 14336 * 2 + 224 < 33500
assert len({(3 * v + j) % 512 for v in range(416, 464) for j in range(3)}) == 144
response_cap = sum(7 * 16**i for i in range(3))
assert response_cap == 1911 and 31 * 2 <= response_cap and 31 * 16 <= response_cap
print("deterministic exact-pass energy 661, sparse support bound", 14336 * 2 + 224)
