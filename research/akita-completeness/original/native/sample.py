import sys
from ast import literal_eval
from math import comb
from pathlib import Path
from struct import iter_unpack

O = Path(sys.argv[1])
R = Path("runs/random")
C = Path("cross")
q = 4294967197
cos = literal_eval(
    (O / "Roots.lean").read_text().split("#", 1)[1].split("end", 1)[0].strip()
)
for d in (64, 128):
    fp = R / f"roots{d}_48.txt"
    if not fp.exists():
        print("roots unrequested", d)
        continue
    e, c, s = map(literal_eval, fp.read_text().splitlines())
    assert e == 1
    assert cos[:: 128 // d] == c and all(
        cos[(64 - (128 // d) * i) % 256] == a for i, a in enumerate(s)
    )
    print("roots", d, len(c) + len(s), "eps", e)


def unrank(n, w, r):
    a = set()
    while w:
        i = max(j for j in range(n) if comb(j, w) <= r)
        a.add(i)
        r -= comb(i, w)
        w -= 1
    return a


def mask(r, h):
    def sign(j):
        return -1 if (r >> j) & 1 else 1

    if h:
        rank = r >> 31
        if rank >= comb(128, 31):
            return None
        p = unrank(128, 31, rank)
        z = {x: sign(j) for j, x in enumerate(sorted(p))}
        if h >= 4:
            for k in range(64):
                ca = sum(v * cos[(2 * k + 1) * i % 256] for i, v in z.items())
                sa = sum(v * cos[(64 - (2 * k + 1) * i) % 256] for i, v in z.items())
                if (abs(ca) + 31) ** 2 + (abs(sa) + 31) ** 2 > (13 << 48) ** 2:
                    return None
        return z
    rank = r >> 41
    a = unrank(64, 31, rank % comb(64, 31))
    b = unrank(33, 10, rank // comb(64, 31))
    return {
        i: (
            sign(sum(j < i for j in a))
            if i in a
            else 2 * sign(31 + sum(j < i - sum(k < i for k in a) for j in b))
        )
        for i in range(64)
        if i in a or i - sum(j < i for j in a) in b
    }


def rows(h, n):
    v = [x[0] for x in iter_unpack("<i", (C / f"L{h}_n{n}_mask").read_bytes())]
    result = []
    stride = [32, 16, 1, 1, 1, 1, 1][h]
    while v:
        k = v.pop(0)
        assert all(x % stride == 0 for x in v[: 2 * k : 2])
        result.append(
            {i // stride: c for i, c in zip(v[: 2 * k : 2], v[1 : 2 * k : 2])}
        )
        v = v[2 * k :]
    return result


for line in (C / "stderr").read_text().splitlines():
    if line.startswith("try "):
        h, n = map(int, line.split()[1:])
    if not line.startswith("rawpreview "):
        continue
    bs = bytes.fromhex(line.split("[", 1)[1].split("]")[0].replace(",", " "))
    count = [1024, 110, 30, 12, 172, 165, 151][h]
    w = [128, 129, 129, 129, 130, 130, 130][h]
    m = [1024, 110, 30, 12, 8, 7, 5][h]
    r = int.from_bytes(bs, "little")
    expected = [
        x for j in range(count) if (x := mask((r >> (j * w)) % 2**w, h)) is not None
    ]
    physical = rows(h, n)
    assert len(bs) == ((count * w + 63) // 64) * 8
    assert len(physical) == m
    assert physical == expected[:m], (h, n, physical[0], expected[0])
    chosen = next(
        (r >> (j * w)) % 2**w
        for j in range(count)
        if mask((r >> (j * w)) % 2**w, h) is not None
    )
    assert mask(chosen ^ 1, h) != physical[0]
    assert mask(chosen ^ (2 ** (41 if h == 0 else 31)), h) != physical[0]
    print("draw", h, n, len(bs), len(physical), len(expected))
    z = [v[0] for v in iter_unpack("<i", (C / f"L{h}_n{n}_z.i32").read_bytes())]
    e = sum(x * x for x in z)
    ok = (
        min(z) >= [-149796, -2184, -2184, -528, -2080, -2080, -32768][h]
        and max(z) <= [112347, 1911, 1911, 495, 2015, 2015, 32767][h]
    )
    if h >= 4:
        ok = ok and e <= [776026197, 1457283367, 1135350370][h - 4]
    if h == 6:
        rice = (sum(9 + (2 * x if x >= 0 else -2 * x - 1) // 256 for x in z) + 7) // 8
        print("rice", rice, len((R / "terminal_payload.bin").read_bytes()))
        assert rice == len((R / "terminal_payload.bin").read_bytes()) <= 24576
    assert ok == (f"kept {h} {n}" in (C / "stderr").read_text().splitlines())
for line in (R / "stderr").read_text().splitlines():
    if not line.startswith("basis "):
        continue
    i, j = map(int, line.split()[1:3])
    got = literal_eval(line.split(" ", 3)[-1])
    target = []
    for k in range(4):
        a = (
            int(k == i + j)
            if i * j == 0
            else int(k == abs(i - j)) * (1 + (i == j))
            + int(i + j < 4 and k == i + j)
            - int(i + j > 4 and k == 8 - i - j)
        )
        target.append(a % q)
    assert got == target
print("basis checked")
