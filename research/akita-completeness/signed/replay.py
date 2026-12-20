from itertools import pairwise, product

if not __debug__:
    raise RuntimeError("Use assertions.")

prime = 4294967197
tempo = {}
rowdata = {}
for i in range(1024):
    positive = (pow(i, 3, 1031) + i) % 1031 <= 515
    coeff = 1 if positive else -1
    z = 11 * i + 2
    r, j = divmod(15360 + z // 8, 256)
    assert (r, j) not in rowdata
    rowdata[r, j] = 2 * coeff, z % 8
    for u in range(11):
        where = divmod(16768 + 11 * i + u, 256)
        tempo[where] = (coeff, u)
    for b in range(8):
        where = divmod(16768 + 11 * i + b * 11 // 8, 256)
        assert where not in rowdata
        rowdata[where] = coeff, 0


def unfolded(rows, columns):
    mat = [[0 for _ in range(8 * len(columns))] for _ in range(8 * len(rows))]
    for i, r in enumerate(rows):
        for h, j in enumerate(columns):
            c, e = rowdata.get((r, j), (0, 0))
            if c:
                for k in range(8):
                    mat[i * 8 + (e + k) % 8][8 * h + k] = (
                        c if e + k < 8 else -c
                    ) % prime
    return mat


def residue(m):
    value = 1
    n = len(m)
    for last in reversed(range(n)):
        pivot = next((j for j in reversed(range(last + 1)) if m[last][j]), None)
        if pivot is None:
            return 0
        if pivot != last:
            value = (prime - value) % prime
            for row in m[: last + 1]:
                row[pivot], row[last] = row[last], row[pivot]
        v = m[last][last]
        value = v * value % prime
        inv = pow(v, prime - 2, prime)
        top = [(j, x * inv % prime) for j, x in enumerate(m[last][:last]) if x]
        for row in m[:last]:
            z = row[last]
            if z:
                for j, sub in top:
                    row[j] = (row[j] - z * sub) % prime
    return value


def check_minors():
    rows = [list(range(60, 108)), [*range(60, 100), *range(101, 106), 107, 108]]
    cols = [[j for j in range(195, 255) if j < 212 or j > 223], [*range(130, 176), 186]]
    norms = [1776840116 * 788670392, 937060269 * 1501171013]
    for rs, js, norm in zip(rows, cols, norms):
        val = residue(unfolded(rs, js))
        print("W^8+1 full determinant", len(rs) * 8, val)
        assert val != 0 and val == norm % prime
    assert residue(unfolded([*range(60, 107), 108], cols[0])) == 0
    agree = {j for j in range(256) if tempo[97, j] == tempo[108, j]}
    assert agree.issuperset(cols[0])
    for start in (32, 54, 76, 88):
        js = list(range(start, start + 8))
        assert all((j in agree) == (start in (32, 76)) for j in js)
        r = 109 if start in (32, 76) else 108
        for j in js:
            u = tempo[r, j][1]
            alternatives = [k for k in range(8 * u, 8 * u + 8) if k % 11 <= 3]
            assert alternatives
            assert all(j == k or tempo[r, k][1] != u for k in js)
    print("duplicate-row control singular and all short-window slopes isolated")


def digits(x, radix, n):
    result = []
    for _ in range(n):
        x, c = divmod(x + radix // 2, radix)
        result.append(c - radix // 2)
    assert x == 0
    return result


def check_placements():
    for t in range(-1024, 1025):
        assert digits(t, 8, 6)[4:] == [0, 0]
    for d in range(4):
        vals = set(range(-(8 ** (d + 1)), 8 ** (d + 1)))
        for j in range(11):
            vals.update(8**j * m + k for m in range(-4, 4) for k in range(-20, 21))
        for m in (-1, 1):
            vals.update(m * (prime // 2 - i) for i in range(100))
        tested = 0
        for x in vals:
            if x < -(prime // 2) or x + 8**d > prime // 2:
                continue
            x1 = x + 8**d
            for sign in (-1, 1):
                a, b = digits(sign * x, 8, 11), digits(sign * x1, 8, 11)
                if a[d + 1 :] == b[d + 1 :]:
                    assert a[:d] == b[:d] and b[d] == a[d] + sign
                    tested += 1
        assert tested > 100
    e0 = {r: {divmod(6 * (43 * r + 1) + i, 256) for i in range(4)} for r in range(60)}
    for a in range(4):
        got = [
            r
            for r, pos in e0.items()
            if any(j // 64 == a and j % 64 < 12 for _, j in pos)
        ]
        assert len(got) == [3, 7, 0, 0][a]
    src = []
    for r, b in product(range(110), range(8)):
        src.extend([(r, b)] * 16)
    y = [src[j] for j in range(29 * 1024 - 15808, len(src), 16)]
    assert len(y) == 12 and len(set(y)) == 12
    bounds = [0, 27, 55, 82, 110]
    selected = []
    forbidden = []
    for left, right in pairwise(bounds):
        for j, pair in enumerate(product(range(left, right), range(8))):
            if 130 <= j <= 191:
                selected.append(pair)
            if pair in y:
                forbidden.append(j)
    assert len(set(selected)) == 248
    assert forbidden == list(range(212, 224))
    assert {r for r, _ in selected} == {
        r for l in [16, 43, 71, 98] for r in range(l, l + 8)
    }
    assert all(
        {(i % 1024) // 256 for i in range(2048 * j, 2048 * (j + 1))} == set(range(4))
        for j in range(16)
    )
    print("digit controls passed, B1 marker addresses", forbidden)


def check_cost():
    assert prime**15872 * 2 > 2 ** (15872 * 32)
    assert 1024 * 32 + 102400 * 4 + 1 + 65534 < 15872 * 32
    regular = (2 * 2048 - 1 - 2048) + 5 * (2 * 256 - 1)
    chain = 2 * ((2 * 128 - 1) + (2 * 64 - 1))
    total = 0
    for a, per_field in enumerate([3, 7, 2, 3] + [0] * 6):
        scalar = regular * (a < 4) + 2 * chain * (a == 0)
        guessed = 32 * (256 + 2 * 128) * (a == 0)
        one = guessed + 1 + 64 * 32 + 8 * (1024 * per_field + scalar)
        two = guessed + 128 * 32 + 4 * (2048 * per_field + scalar)
        total += 2 ** (one + 1) + 2 ** (two + 1)
    assert total * 2**2093 < 2 ** (3072 * 32)
    assert all(
        (2 * 8**d * (prime // (8 ** (d + 1)) + 3)) * 1000 < 251 * prime
        for d in range(4)
    )
    assert 1368 * 251**256 * 2**500 < 1000**256
    assert 128 * 2**175 * 24**128 < 65**128
    assert 251 * (2**47 + 4) < 250 * 2**48
    print("independent integer checks passed")


if __name__ == "__main__":
    check_minors()
    check_placements()
    check_cost()
