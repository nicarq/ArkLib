from pathlib import Path
import random
import sys

from positions import Q, ROOT, assignments, sample, windows

sys.path.insert(0, str(ROOT))
from coupled import fixture

INTERVAL, _ = windows(3)
IMAGES = sorted(sample(180))
REST = sorted(set(range(1024))-set(IMAGES))
MASKS = REST[:180]
PLAIN = REST[180]
TAIL = REST[181:205]
OTHER = REST[205:]
_, HEAD = assignments(180)
FREE = sorted(set(INTERVAL)-set(HEAD))
MAIN = FREE[:180]
LAST = FREE[180:]


def rows(name):
    assert name == "separated"
    rng = random.Random(2891)
    for i in range(1024):
        v = [1]*2560
        if i in MASKS:
            v[HEAD[MASKS.index(i)]] += 1
        elif i in IMAGES:
            for c in MAIN:
                v[c] += 1
            v[MAIN[IMAGES.index(i)]] += 1
        elif i in TAIL:
            v[LAST[TAIL.index(i)]] += 1
        elif i in OTHER:
            for c in HEAD+LAST:
                v[c] = rng.choice((-5, -4, -3, -2, 2, 3, 4, 5))
        yield v


def verify(name):
    assert (len(OTHER), len(HEAD), len(MAIN), len(LAST)) == (639, 180, 180, 24)
    assert set(MASKS).isdisjoint(IMAGES) and set(HEAD+MAIN+LAST) == set(INTERVAL)
    assert (1+len(MAIN))%Q and len(OTHER)*(len(HEAD)+len(LAST)) == 130356
    for i, v in enumerate(rows(name)):
        assert all(a == 1 for a in v[:INTERVAL.start]+v[INTERVAL.stop:])
        diff = {c: v[c]-1 for c in INTERVAL if v[c] != 1}
        if i in IMAGES:
            assert diff == {c: 1+int(j == IMAGES.index(i)) for j, c in enumerate(MAIN)}
        else:
            assert set(diff).isdisjoint(MAIN)
            if i in MASKS:
                assert diff == {HEAD[MASKS.index(i)]: 1}
            elif i in TAIL:
                assert diff == {LAST[TAIL.index(i)]: 1}
            elif i == PLAIN:
                assert not diff
            else:
                assert set(diff) == set(HEAD+LAST)
    Path("selected").write_text("".join(f"{i} {j}\n" for i, j in zip(MASKS, HEAD, strict=True)))
    print("disjoint mask and image rows, rank, unrestricted entries", 180, 385, 130356)


if __name__ == "__main__":
    fixture.rows = rows
    fixture.verify = verify
    fixture.stage("separated")
