from collections import Counter
from itertools import groupby

from ncurve import layout

assert __debug__


def pieces():
    for k in range(256):
        for d in range(3):
            for j in range(16):
                yield "Z", k, d, j
    for name, blocks in (("O", 2), ("T", 8)):
        for t in range(110):
            for b in range(blocks):
                for d in range(8):
                    for j in range(2):
                        yield name, t, d, 2 * b + j
    for name, n in (
        ("cons", 32),
        ("A", 128),
        ("B", 64),
        ("D", 16),
        ("bitsB", 256),
        ("bitsD", 64),
        ("highB", 8),
        ("highD", 8),
        ("bitsB2", 32),
        ("bitsD2", 32),
        ("highB2", 4),
        ("highD2", 4),
        ("pad", 184),
    ):
        for i in range(n):
            yield name, i, 0, 0


def family(cell):
    s, t, _, _ = cell
    if s == "Z":
        return "response"
    if s == "T":
        return "F" if t < 65 else "late"
    if s == "O":
        if t <= 64:
            return "endpoint"
        if 66 <= t < 109:
            return "regular"
        return "special"
    if s.startswith("bits"):
        return "binary"
    if s.startswith("high"):
        return "special"
    if s in ("A", "B", "D"):
        return "regular"
    return s


def classification(k, source):
    at = source[k::512]
    assert len(at) == 60
    affected = [d for s, t, d, _ in at if s == "Z" and 129 <= t < 141]
    assert len(set(affected)) == len(affected)
    parts = Counter(map(family, at))
    assert parts["late"] >= 11 and parts["response"] == 24
    assert all(family(c) == "late" for c in at[48:58])
    assert family(at[58 if k < 192 else 47]) == "late"
    return (
        sum(1 << d for d in affected),
        parts["F"],
        parts["regular"] + parts["late"] - 10,
        parts["cons"],
        parts["endpoint"],
        parts["special"],
    )


def check():
    source = list(pieces())
    assert len(source) == 30 * 1024
    assert [
        sum(128 for _ in group) for _, group in groupby(source, key=lambda x: x[0])
    ] == [
        1572864,
        450560,
        1802240,
        4096,
        16384,
        8192,
        2048,
        32768,
        8192,
        1024,
        1024,
        4096,
        4096,
        512,
        512,
        23552,
    ]
    for k in range(512):
        assert classification(k, source) == layout(k)
    partners = Counter()
    for i, c in enumerate(source):
        if family(c) == "special" or c[:2] == ("O", 64):
            z = source[i ^ 512]
            partners[c[0], z[0]] += 1
            if c[0] == "O" and c[1] in (64, 65):
                assert z[:2] == ("O", c[1] + 16)
            elif c[0] == "O":
                assert c[1] == 109 and z[:2] == ("T", 3) and z[3] >= 12
                assert 416 <= i % 512 < 448
            else:
                assert z[0] == "A"
    assert partners == {
        ("O", "O"): 64,
        ("O", "T"): 32,
        ("highB", "A"): 8,
        ("highD", "A"): 8,
        ("highB2", "A"): 4,
        ("highD2", "A"): 4,
    }
    print(len(source), partners)


if __name__ == "__main__":
    check()
