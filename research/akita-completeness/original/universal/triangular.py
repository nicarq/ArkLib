assert __debug__


def exterior(offsets):
    return {512 * b + j for b in range(1, 8) for j in offsets}


def source(r, j):
    return (512 * r + j - 3312) // 8


donors = (1, 8, 15, 20)
rows = {}
earlier = {}
band = {}
offsets = {}
inner = {}
copies = {}
paired = set(range(560, 566)) | set(range(1232, 1238))
second = set(range(4240, 4800))
J2 = set(range(1840, 1846))
F2 = exterior([(3312 + j) % 512 for j in J2])
reserve = paired | J2 | F2
for r, s in enumerate(donors, 6):
    rows[r] = {source(r, j) for j in range(512) if source(r, j) >= 0}
    earlier[r] = set(range(min(rows[r])))
    p = next(
        j for j in range(0, 512, 8) if j // 8 % 10 == r - 6 and source(r, j) // 10 == s
    )
    offsets[r] = set(range(p, p + 8))
    band[r] = source(r, p) % 10
    copies[r] = {
        j for j in range(512) if source(r, j) >= 0 and source(r, j) % 10 == band[r]
    }
    assert offsets[r] <= copies[r]
    assert all(not offsets[u] & copies[r] for u in range(6, r))
    reserve.update(exterior(copies[r]))
    inner[r] = [j for j in range(272, 512) if source(r, j) // 10 == s][:40]
    assert len(inner[r]) == 40
    assert len({source(r, j) for j in inner[r]}) == 5
    print(
        r,
        s,
        band[r],
        min(offsets[r]),
        min(inner[r]),
        sorted({source(r, j) % 10 for j in inner[r]}),
    )
for r, s in ((10, 27), (11, 29)):
    offsets[r] = set(
        [
            j
            for j in range(512)
            if source(r, j) // 10 == s and exterior([j]).isdisjoint(reserve)
        ][:8]
    )
    assert len(offsets[r]) == 8
    reserve.update(exterior(offsets[r]))
assert all(paired.isdisjoint(exterior(offsets[r])) for r in offsets)
assert all(J2.isdisjoint(exterior(offsets[r])) for r in offsets)
assert all(F2.isdisjoint(exterior(offsets[r])) for r in offsets)
assert F2.isdisjoint(J2 | paired) and J2.isdisjoint(paired)
assert min(reserve) >= 512 and max(reserve) < 4096
assert all(230 <= i // 8 < 300 for i in J2)
assert all(230 <= (i - 2400) // 8 < 300 for i in second)
assert 4 * (560 * 64 - 30000 - 30 * 128) - 4096 >= 3904
assert 4 * (40 * 64 - 255 - 128 - 10 * 128) - 2048 >= 200
print("reserved cells", len(reserve))
