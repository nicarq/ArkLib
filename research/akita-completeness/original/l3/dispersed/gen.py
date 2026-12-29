import os
import sys
from pathlib import Path

from windows import SRC

os.environ["SRC"] = str(SRC.parent)
sys.path.insert(0, str(SRC / "balanced"))
import json
from hashlib import sha256

import reprice

fee = reprice.check_support()
counts = reprice.balanced_rows()
levels = [json.loads(Path("prices.json").read_text())[0]]
for row in (SRC / "balanced" / "knots.txt").read_text().splitlines():
    p, rate, *u = map(int, row.split())
    while len(u) < 375:
        u.append(reprice.upper(rate * u[-1], 10**6))
    levels.append(reprice.prices(u, counts, fee))
y = json.dumps(list(map(min, zip(*levels)))).encode()
assert (
    sha256(y).hexdigest()
    == "dbd8d1cbe48cfd5024a973ed463507739ae2a909f0c505a4b3a7cf4027700d59"
)
Path("levels.json").write_bytes(y)
import opening

opening.tables()
sys.path.insert(0, str(SRC / "separate"))
import offers

offers.main()
