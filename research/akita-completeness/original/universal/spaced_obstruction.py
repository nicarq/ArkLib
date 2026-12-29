from functools import cache

from orderprice import counts
from steppedmiddle import groups

assert __debug__
UNIT = 2_000_000
BITS = 160
SLOTS = 1500
WIDTH = (2 * BITS + 7) // 8
assert WIDTH * 8 == 2 * BITS
PMF = counts(1, 14337)
assert sum(PMF) == 2**512


def pack(v):
    assert 0 < sum(v) < 1 << BITS
    return int.from_bytes(b"".join(x.to_bytes(WIDTH, "little") for x in v), "little")


def trim(v):
    b = v.to_bytes((v.bit_length() + 7) // 8, "little")
    return [
        int.from_bytes(b[i + WIDTH // 2 : i + WIDTH], "little")
        for i in range(0, min(SLOTS * WIDTH, len(b)), WIDTH)
    ]


@cache
def cell(w):
    a = [0] * SLOTS
    for x, p in enumerate(PMF):
        i = w * max(0, x - 4816) ** 2 // UNIT
        if i < SLOTS:
            a[i] += p
    return pack([p >> (512 - BITS) for p in a])


@cache
def power(w, n):
    if n == 0:
        return 1 << BITS
    if n == 1:
        return cell(w)
    return pack(trim(power(w, n // 2) * power(w, n - n // 2)))


@cache
def group(n, c):
    return trim(power(60, c) * power(25, n - c))


def lower(n, c, b):
    total = 0
    v = group(n, c)
    for i in range(len(v) - 1, -1, -1):
        total += v[i]
        if total > 1 << (BITS - b):
            return i


def check():
    parts = []
    for a in range(8):
        ks = [(28 + 8 * a + i) % 64 for i in range(8)]
        for g in [ks] if a != 4 else [ks[:4], ks[4:]]:
            for r in range(3):
                js = {16 * k + i for k in g if k % 3 == r for i in range(16)}
                parts.append((a, js))
    geom = [(a, len(js), sum((3 * j + 1) % 512 < 240 for j in js)) for a, js in parts]
    assert geom == list(groups())
    assert sorted(j for _, js in parts for j in js) == list(range(1024))
    left = [{j % 512 for j in js} for a, js in parts if a < 4]
    assert sorted(j for js in left for j in js) == list(range(512))
    for a, js in parts:
        if a >= 4:
            assert any({j % 512 for j in js} <= parent for parent in left)
    shown = [lower(n, c, 110) for a, n, c in geom if a < 4]
    total = sum(shown) * UNIT
    assert total == 23160000000 > 21200 * 1028**2
    print(110, shown, total, 21200 * 1028**2)


if __name__ == "__main__":
    check()
