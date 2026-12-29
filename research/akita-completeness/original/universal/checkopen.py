import json
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from subprocess import check_output


def invoke(path):
    s, k = check_output([exe, path], text=True).strip().split(" ", 1)
    assert path == k and set(s) <= set("012") and len(s) == 30
    return s


exe = Path(sys.argv[1]).resolve()
data = Path(sys.argv[2]).read_text().splitlines()
with ThreadPoolExecutor(max_workers=2) as pool:
    flags = list(pool.map(invoke, (json.loads(row)[0] for row in data)))
print(Counter(flags))
for line, s in zip(data, flags, strict=True):
    _, e, op, _, _ = json.loads(line)
    for z, u in enumerate(s):
        if u == "2":
            assert not any(e[3072 + 8 * z : 3080 + 8 * z])
Path(sys.argv[3]).write_text("".join(row + "\n" for row in flags))
