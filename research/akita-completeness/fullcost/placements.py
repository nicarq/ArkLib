import sys
from collections import Counter
from fractions import Fraction as F
from math import ceil
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "jointcost"))
import pair as t
from normals import count, slots, roots

if not __debug__:
    raise RuntimeError("Enable assertions.")

Q = t.Q
T = t.SELECT
DENSITY = t.DENSITY
EXTRA = F(427, 10**12)
EDGE = F(1774, 1000)
SLOPE = F(1286, 10**6)
C = F(3, 126976)


def slots_by_label():
    grid = [[] for _ in range(256)]
    whole = {r: [] for r in range(65, 110)}
    for i in range(1024):
        start = 16768 + 11 * i
        if start // 256 == (start + 10) // 256:
            whole[start // 256].append((i, start % 256))
        for u in range(11):
            r, c = divmod(start + u, 256)
            grid[c].append((r, i, u))
    for column in grid:
        assert (
            len(column)
            == len({r for r, i, u in column})
            == len({i for r, i, u in column})
            == 44
        )
        assert Counter(u for _, _, u in column) == Counter({u: 4 for u in range(11)})
    assert min(map(len, whole.values())) >= 11
    i, c = whole[66][0]
    assert (i + 256, c) in whole[77]
    assert {i, i + 256} <= {j for _, j, _ in grid[c]}
    print("matched 256 columns and 45 whole-label rows, opening pair", i, i + 256, c)
    assert T * F(2**32, Q) ** (44 * 512) < DENSITY
    assert all((8 * u + 7) // 11 - 8 * u // 11 <= 1 for u in range(11))


def projection():
    roots()
    slots()
    starts = [6 * (43 * r + 5) - 256 * r for r in range(60)]
    assert starts == list(range(30, 150, 2))
    for b in (0, 32):
        assert 8**32 % Q != 1
        assert all(6 * (43 * r + 5) == 256 * r + starts[r] for r in range(b, b + 17))
        assert {(4 * r + l) % 64 for r in range(b, b + 16) for l in range(4)} == set(
            range(64)
        )
        assert all(pow(8, 2**k, Q) != Q - 1 for k in range(8))
    addresses = set()
    for j in range(128):
        words = set()
        for u in range(11):
            for lane in range(16):
                plane, index = divmod(2048 * u + 16 * j + lane, 256)
                group, digit = divmod(plane, 11)
                word = 256 * group + index
                assert (word, digit) not in addresses
                addresses.add((word, digit))
                words.add(word)
        assert len(words) == 128
    assert len(addresses) == 11 * 2048
    print("two shift bases and all", len(addresses), "digit addresses verified")


def chosen(j, kind):
    remove = {23, 22} if kind == "eleven" else {23}
    if kind == "all":
        remove = set()
    if kind == "split" and any(171 * (j - d) % 512 >= 448 for d in range(3)):
        remove.add(22)
    assert kind in ("eleven", "split", "twelve", "all")
    return set(range(16, 29)) - remove


def layout():
    active = {r: set() for r in range(15, 30)}
    data = [[[] for _ in range(3)] for _ in range(512)]
    for row in range(109):
        for half in range(16):
            for digit in range(8):
                offset = 15808 + 128 * row + 16 * (half // 2) + 2 * digit + half % 2
                block, cell = divmod(offset, 1024)
                active[block].add(row)
                if not 16 <= block < 29:
                    continue
                for d in range(3):
                    data[(3 * cell + d) % 512][d].append((block, row, half))
    missing = set(range(60, 65))
    assert all(rows - missing for rows in active.values())
    for mode in ("eleven", "split", "twelve", "all"):
        totals = Counter()
        skip = (
            missing - {60} if mode == "twelve" else set() if mode == "all" else missing
        )
        for j, planes in enumerate(data):
            blocks = chosen(j, mode)
            n = len(blocks)
            totals[n] += 1
            sets = []
            for d, plane in enumerate(planes):
                assert len(plane) == 26
                left = [(r, h) for b, r, h in plane if b in blocks]
                assert len(left) == len(set(left)) == 2 * n
                assert not {r for r, h in left} & skip
                sets.append(set(left))
            assert not sets[0] & sets[1]
            assert len({r for r, h in sets[2]}) == 2 * n
        print("joint blocks by column", mode, sorted(totals.items()))
        if mode == "split":
            assert totals == {11: 192, 12: 320}


def losses():
    m = max(t.binary_mass(t.packed_rank(r)) for r in range(32, 129))
    parity = DENSITY * 512 * m**11 * 224**8 / (19**4 - 129400) ** 2
    assert parity < F(1, 2**46)
    cofactor = 2 * max(count(128, 2), count(64, 2) + count(64, 3)) + count(128, 2)
    rank = 128 * F(5 * 8**10, Q) ** 128 / F(5**49)
    point = F(172, 10**17) + T * (rank + F(12 * cofactor, Q**4) + F(218, 2**289))
    tests = F(1, 2**59) + F(1, 2**60) + F(1, 2**94) + F(1, 2**2000)
    guard = F(49, 10**16)
    assert (F(202690, 800000)) ** 24 < guard
    assert point + tests + parity + guard < EXTRA
    print(
        "opening, parity and all losses in 10^-15",
        *(ceil(10**15 * x) for x in (point, parity, point + tests + parity + guard)),
    )


def constants():
    assert 448 * F(83776, 126976) <= t.LO
    assert C * F(54408, 1000) <= SLOPE and t.K**2 >= 52 * C**2
    assert C * 11 <= 14 * F(5, 258048)
    assert EDGE**4 > F(99, 10)
    assert t.LO + SLOPE * 60 * 14336 <= t.HI
    assert t.CAP >= 38080 + EDGE * 1057 + 14 + 523
    assert 60 * 103000 * t.K <= 1057
    assert 2 * 103000 * 60 * t.K + 14 + 38080 + 523 <= t.CAP
    assert DENSITY > T * F(2**32, Q) ** (52 * 128)
    print("scalar and edge constants", t.LO, SLOPE, t.K, EDGE, 14)


if __name__ == "__main__":
    slots_by_label()
    projection()
    layout()
    losses()
    constants()
