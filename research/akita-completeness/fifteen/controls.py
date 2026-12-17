from collections import Counter
from itertools import product
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"reference"))
from model import schedule


def strip(a, r=0):
    return set(range(64*a+28+8*r, 64*a+36+8*r))


def b_support(i):
    return {((i%128)*88+j)//8 for j in range(88)}


def d_support(i):
    return {(11*i+j)//8 for j in range(11)}


def t_support(k):
    return {j%256 for j in range(6*k, 6*k+6) if j < 5*256}


def geometry():
    assert schedule()[:2] == [(8, 6), (16, 3)]
    assert 16768+1024*11 == 28032 == 109*256+128
    assert 109*256+195 == (57546368+2047)//2048
    location = 15*1024
    opening = 256*2048*3//128
    images = opening+110*512*8//128
    assert location == opening+96*512*8//128
    assert (images-location)//16 == 28
    groups = Counter((x-images)//128 for x in range(images, location+1024))
    assert groups == {0: 128, 1: 128, 2: 128, 3: 128, 4: 64}
    pieces = Counter((x-images)//128 for x in range(location+32*16, location+1024))
    assert pieces == {**groups, 0: 64}
    assert [32*n//2048 for n in (8*256, 256, 128, 128)] == [32, 4, 2, 2]
    assert 2048*(32-28) == 8192
    print("28 opening groups, 36 T1 groups, 32 T1 groups after removing F0")


def single_row(r):
    H = set.union(*(strip(a, r) for a in range(10)))-set(range(32))
    allowed = {k for k in range(2560) if k not in H and not H & t_support(k)}
    anchored = {k for k in allowed if 6*k//256 == (6*k+5)//256 == r}
    assert (len(H), len(allowed), len(anchored)) == (
        (76, 2448, 31), (80, 2446, 33), (80, 2446, 28), (80, 2443, 34))[r]
    if r == 0:
        assert set(range(5)) <= anchored and 5 not in allowed
    touched_by = {h for h in range(2560) if h in H}
    for row in range(5):
        touched_by.update((256*row+h)//6 for h in H if h < 256)
    assert allowed == set(range(2560))-touched_by
    counts = Counter()
    touched = Counter()
    for i in range(1024):
        b, d = b_support(i), d_support(i)
        assert b == set(range(11*(i%128), 11*(i%128)+11))
        blocked = []
        for a in range(10):
            candidates = strip(a, r) & H
            if candidates-b-d:
                continue
            blocked.append(a)
            J = candidates-d
            assert min(J) >= 32 and J <= b and len(J) in {7, 8}
            assert sorted(J) == list(range(min(J), max(J)+1))
            read = {(8*h+x-88*(i%128))//11 for h in J for x in range(8)}
            direct = {j//11 for j in range(88) if (88*(i%128)+j)//8 in J}
            assert read == direct and max(read) <= 7 and len(read) < len(J)
            touched[len(J), len(read)] += 1
        counts[tuple(blocked)] += 1
    assert max(map(len, counts)) == 1 and counts[()] == (991, 992, 1000, 992)[r]
    assert touched == ({(8, 7): 16, (8, 6): 16, (7, 6): 1}, {(8, 7): 16, (8, 6): 16},
                       {(8, 7): 8, (8, 6): 16}, {(8, 7): 16, (8, 6): 16})[r]
    if r == 0:
        assert counts == {(): 991, (2,): 8, (3,): 8, (7,): 8, (8,): 8, (9,): 1}
        assert strip(9) & d_support(439) == {604} and strip(9)-{604} <= b_support(439)
    print("T1", r, len(allowed), "allowed columns,", len(anchored), "possible anchors")
    print("placements", counts[()], "free,", sum(touched.values()), "with B0", sorted(touched.items()))
    return anchored


def read_certificate(rows, columns, r, equal_rows=None):
    if not any(6*k//256 == (6*k+5)//256 == r for k in columns):
        return None
    used = set(range(32)) | columns | set.union(*(t_support(k) for k in columns))
    used.update(*[d_support(i) for i in rows])
    identities = equal_rows if equal_rows is not None else {i: i for i in rows}
    classes = {}
    for i in sorted(rows):
        classes.setdefault((i%128, identities[i]), i)
    result = []
    for a in range(10):
        addresses = strip(a, r)-used
        exposed = {j: {i for i in classes.values() if j in b_support(i)} for j in addresses}
        if any(not hit for hit in exposed.values()):
            result.append("free")
            continue
        for i in classes.values():
            J = {j for j in addresses if exposed[j] == {i}}
            loads = {j for j in J if sum(j in b_support(h) for h in rows) > 1}
            if loads:
                patterns = {tuple(h//128 for h in sorted(rows) if j in b_support(h)) for j in J}
                assert len(patterns) == 1
            K = {(8*j+x-88*(i%128))//11 for j in J for x in range(8)}
            if len(J) > len(K):
                result.append((i, len(J), len(K)))
                break
        else:
            return None
    return result


def sparse_inputs():
    for rows in ((802,), (11, 58, 104, 151, 197, 244, 337, 663)):
        used = set(range(32)) | t_support(0)
        for i in rows:
            used.update(b_support(i), d_support(i))
        free = [min(strip(a)-used) for a in range(10)]
        print("sparse", *rows, "free", *free)
    test = read_certificate({14, 20, 43, 49}, {0}, 0)
    assert test is not None and test.count("free") == 6
    double = read_certificate({14, 142}, {0}, 0, {14: (1,), 142: (1,)})
    assert double is not None and double[2] == (14, 8, 7)
    assert read_certificate({14, 142}, {0}, 0, {14: (1,), 142: (2,)}) is None
    assert read_certificate({14}, {5}, 0) is None
    print("coincident B0 addresses with equal rows", double[2], "and with unequal rows unresolved")
    print("multiple B0 rows on distinct strips", *test)


def response():
    for k in range(43, 170):
        assert 1 <= 6*k//256 <= (6*k+5)//256 <= 3
    for support, level in (({1}, 0), ({43, 64}, 1), ({0}, 0)):
        slots = {u%256 for k in support for u in range(6*k, 6*k+6) if u//256 == level}
        assert bool(support-slots) == (support != {0})
    assert all(640 <= i+640 < 2560 for i in range(1024))
    for h in range(5):
        assert all(any(k%5 == h for k in range(lo, hi)) for lo, hi in ((43, 170), (640, 2560)))
    for k in range(640):
        assert 640 <= k+640 < 2560 and k%5 == (k+640)%5
    print("support controls for full tail, two bands, one band and proportional row")


def ordinary():
    def mul(x, y):
        z = [0]*(2*len(x))
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                z[i+j] += a*b
        return z

    def reduce(z):
        return [x-y for x, y in zip(z[:2], z[2:])]

    def quotient(m, mask, u):
        a = mul(mask, reduce(mul(m, u)))
        b = mul(reduce(mul(mask, m)), u)
        c = [x-y for x, y in zip(a, b)]
        assert reduce(c) == [0, 0] and c[-1] == 0
        return c[2]

    pairs = list(product(range(-2, 3), repeat=2))
    assert all(quotient([s, 0], a, u) == 0 for s in range(-2, 3) for a in pairs for u in pairs)
    assert quotient([0, 1], [1, 0], [0, 1]) != 0
    print("scalar quotient cancels, nonscalar ordinary quotient can survive reduction")


def adaptive():
    points = set(product(range(5), repeat=2))
    lists = [{(x, m*x%5) for x in range(5)} for m in range(5)]
    assert all(len(row) == 5 for row in lists)
    assert len(set.union(*lists)) == 21
    assert sum((x, y) in lists[(y*pow(x, -1, 5))%5 if x else 0] for x, y in points) == 21
    print("adaptive line hits 21 of 25 points, fixed line 5 of 25")


if __name__ == "__main__":
    geometry()
    assert len(set.union(*(single_row(r) for r in range(4)))) == 126
    sparse_inputs()
    response()
    ordinary()
    adaptive()
