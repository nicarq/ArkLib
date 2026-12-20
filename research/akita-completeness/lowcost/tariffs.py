import json
import sys
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "directl3"))
import images

levels = images.LEVELS
prices = [images.rates(i) for i in range(4)]
columns = [images.t.band(j) for j in range(512)]
payload = json.dumps([levels, prices])
digest = sha256(payload.encode()).hexdigest()
assert digest == "1b403d6fc1592cc5ae09974e4ec02e137c8ceafaa568f48a6db9476aaca4c73c"
assert [columns.count(i) for i in range(4)] == [80, 160, 32, 240]
Path(sys.argv[1]).write_text(json.dumps([levels, prices, columns]))
print("reconstructed levels", len(levels), "rates", list(map(len, prices)), digest)
