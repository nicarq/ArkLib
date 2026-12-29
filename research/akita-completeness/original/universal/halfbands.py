from collections import Counter, defaultdict
from fractions import Fraction as Q

from rawface import eta
from vectorprice import costs

assert __debug__
ROWS = (0, 1, 2, 3, 4, 5, 10, 11)


def striped(r, offset=0):
    c = sorted({j // 3 for j in range(64 * r, 64 * r + 64)})
    f = [i for i in c if all((3 * i + j) // 64 == r for j in range(3))]
    b = f[:4] + f[-4:]
    assert len(c) == 22 and len(set(b)) == 8
    assert min(b[4:]) - max(b[:4]) >= 11
    g = defaultdict(list)
    hits = defaultdict(set)
    for t in range(110):
        for col in b:
            start = 256 * t + col - 16768
            if not 0 <= start < 11264:
                continue
            for i in range(8):
                k, j = divmod(8 * start + i, 11)
                g[k].append(j)
                hits[t].add(col)
    assert len(hits) == 44 and all(h == set(b) for h in hits.values())
    assert Counter(map(len, g.values())) == Counter(
        {11: 176, **dict.fromkeys(range(1, 11), 16)}
    )
    packets = defaultdict(set)
    for k, letters in g.items():
        assert letters == list(range(len(letters))) or letters == list(
            range(11 - len(letters), 11)
        )
        packets[k // 8].add(k % 8)
    assert len(packets) == 112
    assert Counter(map(len, packets.values())) == {4: 48, 3: 32, 2: 16, 1: 16}
    delta = 0
    for part in packets.values():
        assert max(part) - min(part) < 4
        touched = {256 * j + i for i in range(offset, 256, 4) for j in part}
        family = {
            (e + h + v) % 2048 for e in touched for h in (0, 1024) for v in range(4)
        }
        assert len(family) == 8 * len(touched)
        delta += len(family)
    assert delta == 172032
    return packets


def exponent(d, c=0):
    return 3 * (4096 - d - Q(64 * 336 + c, 44))


def check():
    for r in ROWS:
        striped(r)
    sites = {-i % 128 for i in (*range(16), *range(64, 80))}
    span = {(i + j) % 128 for i in sites for j in range(4)}
    assert len(span) == 38
    assert (len(span) + 3) * 16 * 24 == 8 * 1968
    assert exponent(1968) > 4917
    assert exponent(1968, 2080) == 4776
    assert 44 * (383 // 8) <= 2080 < 44 * (384 // 8)
    assert 3 * 64 * 10 <= 2080
    assert 4 * (1024 + 205) < 4917
    assert 4 * (1024 + 170) == 4776
    extra = 2**136 * 160 * (Q(1, 2**170) + 256 * eta**64 * Q(1, 2**166))
    assert extra < Q(4, 100000)
    e, _ = costs()
    assert e + extra < Q(5, 1000)
    print("added", float(extra), "total", float(e + extra))


if __name__ == "__main__":
    check()
