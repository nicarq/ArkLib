import json
import sys
from fractions import Fraction as F
from math import comb
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

rows = json.loads(Path(sys.argv[1]).read_text())["rows"]
(schedule,) = [
    r["schedule"]
    for r in rows
    if r["schedule"]["root"]["params"]["groups"]["entries"][0]["profile"]["group"][
        "num_vars"
    ]
    == 30
]
levels = [schedule["root"], *schedule["recursive_folds"][:2]]
groups = [l["params"]["groups"]["entries"] for l in levels]
assert all(len(g) == 1 for g in groups)
profiles = [g[0]["profile"] for g in groups]
opens = [g[0]["opening"] for g in groups[:2]]
matrices = [p["inner"]["matrix"] for p in profiles]
big, other, small = [m["security_route"]["Linf"]["ring_dimension"] for m in matrices]
assert big == other == 2048 and small == 128
width0, width1, width2 = [m["input_width"] for m in matrices]
n0, n1, n2 = [p["blocks"]["live_blocks"] for p in profiles]
nout = matrices[2]["output_rank"]
assert all(m["output_rank"] == 1 for m in matrices[:2])
assert nout == 10 and n2 == 30
partial = [
    4 * o["opening_method"]["SubringCoefficientPacking"]["challenge_subring_dimension"]
    for o in opens
]
z0, z1 = [w * o["num_digits_fold"] * big for w, o in zip((width0, width1), opens)]
e0, e1 = [n * c * o["num_digits_open"] for n, c, o in zip((n0, n1), partial, opens)]
t0, t1 = [p["outer"]["digits"]["num_digits"] * big for p in profiles[:2]]
s1_tail = set(
    range(
        (z0 + e0 + n0 * t0) // big,
        profiles[1]["blocks"]["live_ring_elements_per_claim"],
    )
)
assert {s // width1 for s in s1_tail} == {109}
forbidden = {s % width1 for s in s1_tail}
assert forbidden == set(range(128, 195))
unit = width2 * small


def blocks(start, size):
    return set(range(start // unit, (start + size - 1) // unit + 1))


response_width = z1 // width1
resp_blocks = set(range(z1 // unit)) - set().union(
    *(blocks(j * response_width, response_width) for j in forbidden)
)
assert resp_blocks == {0, 1, 2, 3, 4, 5, 10, 11}
assert {s // width1 for s in range(z0 // big)} == set(range(60))
for c in range(60):
    assert blocks(z1 + c * e1 // n1, e1 // n1) == {12 + c // 32}
    if c >= 32:
        assert blocks(z1 + e1 + c * t1, t1 // 2) <= set(range(19, 23))
assert (
    min(s // opens[0]["num_digits_fold"] for s in range(32 * width1, z0 // big)) == 1365
)
classes = {27: [], 28: [], 29: []}
for i in range(n0):
    slots = range((z0 + e0 + i * t0) // big, (z0 + e0 + (i + 1) * t0) // big)
    assert not set(slots) & s1_tail
    h = slots[0] // width1
    win = blocks(z1 + e1 + h * t1, t1) - {29}
    assert win <= set(range(23, 29)) and bool(win) == (h <= 108)
    if h <= 95:
        assert blocks(z1 + h * e1 // n1, e1 // n1) == {14}
        continue
    use = any(
        len(b) == 1 and b <= resp_blocks
        for j in slots
        for b in [blocks((j % width1) * response_width, response_width)]
    )
    if not win:
        assert use and h == 109
        classes[29].append((i, h))
    elif len(win) == 1 and not use:
        classes[next(iter(win))].append((i, h))
slice_rows = n0 // profiles[0]["outer_slice_count"]


def positions(start, length):
    return set(range(start // small, (start + length - 1) // small + 1))


for label, pairs in classes.items():
    busy = positions(0, width1 * big) | positions(1365 * big, (width0 - 1365) * big)
    for i, h in pairs:
        busy.update(positions(i * e0 // n0, e0 // n0))
        busy.update(positions((i % slice_rows) * t0, t0))
    free = []
    for a in range(4, nout):
        taps = set()
        for i, h in pairs:
            start = z1 + h * e1 // n1
            assert blocks(start, e1 // n1) == {15}
            taps.update(positions(start % unit + a * unit, e1 // n1))
        if busy.isdisjoint(taps):
            free.append(a)
    print(label, len(pairs), free)
    assert (len(pairs), free) == {
        27: (28, [4, 6, 7, 8, 9]),
        28: (55, [4, 5, 8, 9]),
        29: (11, [4, 5, 6, 7, 8, 9]),
    }[label]
q = 2**32 - 99
loss = F(1003291, 10**6) * (
    F(3, 2**129)
    + F(24, q**4)
    + F(3, q**1024)
    + F(3, 2**767)
    + F(2, 2**19450)
    + F(12, 2**161)
)
assert loss < F(1, 2**90)
print("Exception including twelve optional codec charges < 2^-90")

transitions = []
for col in range(256, width0):
    slots = range(
        col * opens[0]["num_digits_fold"], (col + 1) * opens[0]["num_digits_fold"]
    )
    possible = {slot // width1 for slot in slots}
    common = set(range(30))
    for h in possible:
        halves = [blocks(z1 + e1 + h * t1 + a * t1 // 2, t1 // 2) for a in (0, 1)]
        assert all(len(b) == 1 for b in halves)
        common &= set.union(*halves)
    assert common and common <= set(range(16, 23))
    if min(possible) < 32 <= max(possible):
        transitions.append((col, possible, common))
assert transitions == [(1365, {31, 32}, {19})]
print("Transition", transitions)

for b in range(23, 29):
    inputs = [h for h in range(n1) if b in blocks(z1 + e1 + h * t1, t1)]
    assert min(inputs) >= 60 and max(inputs) <= 108
for i, _ in classes[29]:
    start = (z0 + e0 + i * t0) // big
    triples = [
        blocks(j % width1 * response_width, response_width)
        for j in range(start, start + t0 // big)
    ]
    assert any(len(t) == 1 and t <= resp_blocks for t in triples)
    if i < 1015:
        assert {0} in triples

late = range(1015, n0)
pivots = {((z0 + e0 + (i + 1) * t0) // big - 1) % width1 for i in late}
busy = set(range(32)) | set(range(1365, width0))
for i in late:
    busy.update(range(i * e0 // n0 // big, ((i + 1) * e0 // n0 - 1) // big + 1))
    busy.update(range((i % slice_rows) * t0 // big, (i % slice_rows + 1) * t0 // big))
assert not pivots & (busy | forbidden)
assert len(pivots) == len(late) and min(pivots) == 39 and max(pivots) == 127
print("Free L0 addresses for T1[109]", sorted(pivots))
outer_width = profiles[1]["outer"]["matrix"]["input_width"]
native = profiles[1]["outer"]["matrix"]["sis_table_key"]["ring_dimension"]
assert outer_width * native // big == 224 and e1 // big == 220
busy.update(range(max(outer_width * native, e1, width1 * big) // big))
start = z1 + e1 + 109 * t1
assert blocks(start, t1) == {29}
assert (start % unit) // big == 4 and t1 // big == 8
for a in range(4, nout):
    strip = set(range(a * unit // big, (a + 1) * unit // big))
    assert not strip & busy
    busy.update(strip)
print("Free disjoint output strips", list(range(4, nout)))

rank = F(2**33, q) ** 256 * (
    F(comb(2048, 128) * q**128, 8**1792) + F(2 * comb(1024, 64) * q**64, 8**1536)
)
assert rank < F(1, 2**338)
exc = F(1003291, 10**6) * (
    F(2, 2**128)
    + F(1, 2**338)
    + F(1, q**128)
    + F(24, q**4)
    + F(4, q**1024)
    + F(3, 2**767)
    + F(1, 2**129)
    + F(2, 2**19450)
)
assert exc < F(1, 2**90)
print("Rank and extra exception ceilings hold")

high = set(range(6 * unit // big, nout * unit // big))
assert high == set(range(384, 640))
used = set(range(32)) | set(range(1365, width0))
seen = set()
for i, h in classes[27]:
    used.update(range(i * e0 // n0 // big, ((i + 1) * e0 // n0 - 1) // big + 1))
    used.update(range((i % slice_rows) * t0 // big, (i % slice_rows + 1) * t0 // big))
    start = (z0 + e0 + i * t0) // big
    cands = [
        blocks((j % width1) * response_width, response_width)
        for j in range(start, start + t0 // big)
    ]
    valid = [next(iter(t)) for t in cands if len(t) == 1]
    assert valid and valid[0] == min(valid) and set(valid) <= set(range(6, 10))
    seen.add(valid[0])
assert high.isdisjoint(used)
print(
    "Additional W=27 strips",
    min(high),
    max(high),
    "eligible rows",
    len(classes[27]),
    "blocks",
    sorted(seen),
)

reserve = F(1003291, 10**6) * (
    F(88, 2**98) + F(264, 2**129) + F(8, 2**130) + 80 * q**64 * F(33**2, q) ** 1024
)
assert reserve < F(1, 2**91)
