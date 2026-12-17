from hashlib import sha256
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "columns"))
from energy import GRID, UNIT, TERMS, convex_cover, binomial_prices
from rotation import mix, TOTAL, SCALE, ceildiv

END = 104000


def majorant(path):
    digest = (ROOT / "columns/signs.sha256").read_text().split()[0]
    assert sha256(path.read_bytes()).hexdigest() == digest
    cost = convex_cover(path)
    tails = [int(a)+int(b) for _, a, b in map(str.split, path.read_text().splitlines())]
    assert len(tails) == TERMS*256+1
    for _ in range(7):
        for parity in (0, 1):
            for i in range(2+parity, TERMS, 2):
                left, here, right = cost[i-1:i+2]
                floor = max(2*left-cost[i-2], 2*right-cost[i+2] if i+2 <= TERMS else 0)
                for r in range(256):
                    floor = max(floor, ceildiv(256*tails[i*256+r]-r*right, 256-r),
                                ceildiv(256*tails[i*256-r]-r*left, 256-r))
                assert floor <= here
                cost[i] = floor
    while len(cost) <= END//256+1:
        cost.append(2*cost[-1]-cost[-2])
    assert all(0 <= b-a <= c-b for a, b, c in zip(cost, cost[1:], cost[2:]))
    for v, x in enumerate(tails):
        k, r = divmod(v, 256)
        assert x*256 <= (256-r)*cost[k]+r*cost[k+1]
    return cost


def active_prices(cost):
    binomial = binomial_prices(cost)
    law = mix()
    missing = TOTAL-sum(law.values())
    mean = GRID*31//128
    assert 0 <= missing < TOTAL and 128*mean == 31*GRID
    out = [0]
    for m in range(1, len(cost)):
        total = missing*UNIT
        for (left, right), mass in law.items():
            lo = max(0, GRID*(31*m-left)//(126*m))
            hi = min(GRID, ceildiv(GRID*(31*m+right), 126*m))
            assert lo <= mean <= hi
            if lo == hi:
                value = binomial(m, lo)
            else:
                value = ceildiv((hi-mean)*binomial(m, lo)+(mean-lo)*binomial(m, hi), hi-lo)
            total += mass*value
        out.append(ceildiv(128*SCALE*total, TOTAL*UNIT))
    assert max(out) < SCALE
    return out


def table(path):
    p = active_prices(majorant(path))
    rows = []
    for e in range(0, END+1, 50):
        i, r = divmod(e, 256)
        rows.append((e, ceildiv((256-r)*p[i]+r*p[i+1], 256)))
    assert rows[0] == (0, 0)
    assert all(x <= y for (_, x), (_, y) in zip(rows, rows[1:]))
    return rows


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    for e, value in table(Path(sys.argv[1])):
        print(e, value)
