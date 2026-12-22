from layout_check import physical
from total import *
from stronger import gains
from lift import src, obs
from slice_check import budget
from b0mid import middle
from collections import defaultdict


def windows(b):
    active = defaultdict(list)
    for d in range(11):
        j = 128 * 2048 + (256 + 2048) * 11 + 11 * 256 * b + 256 * d
        c = divmod(j, 2048)[0]
        active[c].append(d)
    out = []
    for c, d in active.items():
        if len(d) < 2:
            continue
        x, _ = budget(len(d), int(10 in d))
        out.append((48 * c, 9520 - ceil(x + F(14336, 2**199))))
        n = len(d) - (10 in d)
        if n >= 3:
            out.append((48 * c + 16, middle(n)))
    return out


def check():
    for a in range(11):
        for k in range(16):
            for u in range(8):
                for j in range(16):
                    r = 2048 * a + 128 * k + 16 * u + j
                    t = r // 256
                    y = r % 256
                    assert (t, y) == (
                        8 * a + (8 * k + u) // 16,
                        16 * ((8 * k + u) % 16) + j,
                    )
    for j in range(16):
        for v in (1, 2, 3):
            assert obs(4 * j + v) == obs(4 * j + 64 + 4 - v)
    print("T0 scalar order and packing verified")
    for full in (False, True):
        records = {}
        cover = {b: windows(b) for b in range(8)}
        best = (10**9,)
        for v, i, r, b, e in gains(full):
            signature = i, r % 8, 0 if r < 27 else 1 if r < 55 else 2, b, e
            if signature not in records:
                f = physical(i, r, b, e, full)
                if not full and i >= 384 and r >= 55:
                    for p in range(384, 400):
                        f[p] = max(f[p], 9519)
                for k in range(8) if full else [i // 128]:
                    for start, val in cover[k]:
                        for p in range(start, start + 16):
                            f[p % 1024] = max(f[p % 1024], val)
                records[signature] = sum(f.values())
                if v < 6292232:
                    if i >= 384:
                        for p in range(384, 400):
                            f[p] = max(f[p], 2266)
                    else:
                        for p in range(384, 400):
                            f[p] = max(f[p], 9519)
                    for p in range(832, 840):
                        f[p] = max(f[p], 2309)
                    assert sum(f.values()) >= 6292232
            assert records[signature] == v
            best = min(best, (v, i, r, b, e))
        print(
            "full",
            full,
            "direct placement checks",
            len(records),
            "before singleton refinement",
            best,
        )


if __name__ == "__main__":
    check()
